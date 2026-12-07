/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * Copyright 2023-2026 The Konstraints Authors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

package tools.aqua.konstraints.smt

import java.math.BigDecimal
import java.math.BigInteger
import kotlin.fromBits
import kotlin.text.toString

/**
 * Any form of bitvector literals either
 * - All binaries #bX of sort (_ BitVec m) where m is the number of digits in X or
 * - All hexadecimals #xX of sort (_ BitVec m) where m is 4 times the number of digits in X.
 */
class BitVecLiteral
private constructor(
    vector: String,
    val numBits: Int,
    val isBinary: Boolean,
    val value: BigInteger,
) : Literal<BitVecSort>(LiteralString(vector), BitVecSort(numBits)) {
  companion object {
    internal fun constructFromHex(hex: String, bits: Int): BitVecLiteral {
      // here we pad the string to get a literal of the correct length, so that later
      // when we serialize it there is no bit length miss match

      require(bits % 4 == 0)
      hex.padStart(bits / 4, '0')

      return BitVecLiteral("#x$hex", bits, false, BigInteger(hex))
    }

    internal fun constructFromBin(bin: String, bits: Int): BitVecLiteral {
      return BitVecLiteral("#b${bin.padStart(bits, '0')}", bits, true, BigInteger(bin))
    }

    operator fun invoke(vector: String): BitVecLiteral =
        if (vector.isSMTBinary()) {
          BitVecLiteral(vector, vector.length - 2)
        } else if (vector.isSMTHex()) {
          BitVecLiteral(vector, (vector.length - 2) * 4)
        } else if (vector.isSMTBitvecShorthand()) {
          val tokens = vector.split(' ')
          BitVecLiteral(tokens[1], tokens[2].trim(')').toInt())
        } else {
          throw IllegalArgumentException("$vector is not a valid bitvector literal.")
        }

    operator fun invoke(vector: String, bits: Int) =
        if (vector.isSMTBinary()) {
          require(vector.length - 2 <= bits) {
            "BitVec literal $vector can not fit into request number of $bits bits"
          }
          BitVecLiteral(vector, bits, true, vector.substring(2).toBigInteger(2))
        } else if (vector.isSMTHex()) {
          require((vector.length - 2) * 4 <= bits) {
            "BitVec literal $vector can not fit into request number of $bits bits"
          }
          BitVecLiteral(vector, bits, false, vector.substring(2).toBigInteger(16))
        } else if (vector.startsWith("bv") && vector.substring(2).all { it.isDigit() }) {
          BitVecLiteral("(_ $vector $bits)", bits, false, vector.substring(2).toBigInteger(10))
        } else {
          throw IllegalArgumentException("$vector is not a valid bitvector literal.")
        }

    /** Convert the base10 [value] to a bitvector representation of the same numeral */
    operator fun invoke(value: Byte) = invoke("#x${value.toString(16)}")

    /**
     * Convert the base10 [value] to a bitvector representation of the same numeral with [bits]
     * width
     */
    operator fun invoke(value: Byte, bits: Int) = constructFromBin(value.toString(2), bits)

    /** Convert the base10 [value] to a bitvector representation of the same numeral */
    operator fun invoke(value: Short) = invoke("#x${value.toString(16)}")

    /**
     * Convert the base10 [value] to a bitvector representation of the same numeral with [bits]
     * width
     */
    operator fun invoke(value: Short, bits: Int) = constructFromBin(value.toString(2), bits)

    /** Convert the base10 [value] to a bitvector representation of the same numeral */
    operator fun invoke(value: Int) = invoke("#x${value.toString(16)}")

    /**
     * Convert the base10 [value] to a bitvector representation of the same numeral with [bits]
     * width
     */
    operator fun invoke(value: Int, bits: Int) = constructFromBin(value.toString(2), bits)

    /** Convert the base10 [value] to a bitvector representation of the same numeral */
    operator fun invoke(value: Long) = invoke("#x${value.toString(16)}")

    /**
     * Convert the base10 [value] to a bitvector representation of the same numeral with [bits]
     * width
     */
    operator fun invoke(value: Long, bits: Int) = constructFromBin(value.toString(2), bits)

    /** Convert the base10 [value] to a bitvector representation of the same numeral */
    operator fun invoke(value: BigInteger) = invoke("#x${value.toString(16)}")

    /**
     * Convert the base10 [value] to a bitvector representation of the same numeral with [bits]
     * width
     */
    operator fun invoke(value: BigInteger, bits: Int) = constructFromBin(value.toString(2), bits)

    private val theoriesSet = setOf(Theories.FIXED_SIZE_BIT_VECTORS, Theories.FLOATING_POINT)
  }

  val rawBits = value.toString(2).padStart(numBits, '0')

  override val theories: Set<Theories>
    get() = theoriesSet

  override val sort = BitVecSort(numBits)

  override fun toString() = symbol.toString()

  override fun copy(children: List<Expression<*>>): Expression<BitVecSort> = this

  override fun equals(other: Any?) =
      if (this === other) true
      else if (other !is BitVecLiteral) false
      else sort.bits == other.sort.bits && value == other.value

  override fun hashCode(): Int {
    var result = super.hashCode()
    result = 31 * result + numBits
    result = 31 * result + isBinary.hashCode()
    result = 31 * result + rawBits.hashCode()
    result = 31 * result + sort.hashCode()
    result = 31 * result + theories.hashCode()
    return result
  }
}

/** Convert [this] to a bitvector, that represents the same number. */
fun Byte.bitvec() = BitVecLiteral(this)

/** Convert [this] to a bitvector with width [bits], that represents the same number. */
fun Byte.bitvec(bits: Int) = BitVecLiteral(this, bits)

/** Convert [this] to a bitvector, that represents the same number. */
fun Short.bitvec() = BitVecLiteral(this)

/** Convert [this] to a bitvector with width [bits], that represents the same number. */
fun Short.bitvec(bits: Int) = BitVecLiteral(this, bits)

/** Convert [this] to a bitvector, that represents the same number. */
fun Int.bitvec() = BitVecLiteral(this)

/** Convert [this] to a bitvector with width [bits], that represents the same number. */
fun Int.bitvec(bits: Int) = BitVecLiteral(this, bits)

/** Convert [this] to a bitvector, that represents the same number. */
fun Long.bitvec() = BitVecLiteral(this)

/** Convert [this] to a bitvector with width [bits], that represents the same number. */
fun Long.bitvec(bits: Int) = BitVecLiteral(this, bits)

/** Convert [this] to a bitvector, that represents the same number. */
fun BigInteger.bitvec() = BitVecLiteral(this)

/** Convert [this] to a bitvector with width [bits], that represents the same number. */
fun BigInteger.bitvec(bits: Int) = BitVecLiteral(this, bits)

/**
 * d Floating-point literal.
 *
 * (fp [sign] [exponent] [significand])
 */
data class FloatingPointLiteral(
    val sign: Expression<BitVecSort>,
    val exponent: Expression<BitVecSort>,
    val significand: Expression<BitVecSort>,
) :
    Literal<FloatingPointSort>(
        LiteralString("(fp $sign $exponent $significand)"),
        FloatingPointSort(exponent.sort.bits, significand.sort.bits + 1),
    ) {

  init {
    // floating point literals may containt
    // 1. Bitvector literals
    // 2. Free constants
    // 3. Defined functions
    // 4. terms that only contain the above mentioned sub-terms
    // e.g. ((_ extract 1 1) foo) is allowed where foo is a user-declared constant
    // ((_ extract 1 1) (foo true)) is not allowed where foo is a user-declared function of arity 1
    require(sign.sort.bits == 1)
    require(sign.all { it !is UserDeclaredExpression || it.children.isEmpty() }) {
      "Expected bitvector constant but got $sign!"
    }
    require(sign.all { it !is UserDeclaredExpression || it.children.isEmpty() }) {
      "Expected bitvector constant but got $exponent!"
    }
    require(sign.all { it !is UserDeclaredExpression || it.children.isEmpty() }) {
      "Expected bitvector constant but got $significand!"
    }
  }

  companion object {
    operator fun invoke(value: Double): FloatingPointLiteral {
      // TODO special cases (NaN, Inf etc.)
      val bitvec =
          value
              .toRawBits() // get the bit representation as integer value
              .toULong() // convert to uint so that toString does not produce a '-' sign
              .toString(2) // convert to binary representation
              .padStart(64, '0') // pad start since toString drops leading zeros

      return FloatingPointLiteral(
          "#b${bitvec.substring(0..0)}".bitvec(),
          "#b${bitvec.substring(1..11)}".bitvec(),
          "#b${bitvec.substring(12)}".bitvec(),
      )
    }

    operator fun invoke(value: Float): FloatingPointLiteral {
      // TODO special cases (NaN, Inf etc.)
      val bitvec =
          value
              .toRawBits() // get the bit representation as integer value
              .toUInt() // convert to uint so that toString does not produce a '-' sign
              .toString(2) // convert to binary representation
              .padStart(32, '0') // pad start since toString drops leading zeros

      return FloatingPointLiteral(
          "#b${bitvec.substring(0..0)}".bitvec(),
          "#b${bitvec.substring(1..8)}".bitvec(),
          "#b${bitvec.substring(9)}".bitvec(),
      )
    }

    private val theoriesSet = setOf(Theories.FLOATING_POINT)
  }

  override val theories: Set<Theories>
    get() = theoriesSet

  override fun copy(children: List<Expression<*>>): Expression<FloatingPointSort> = this

  override fun equals(other: Any?) =
      if (this === other) true
      else if (other !is FloatingPointLiteral) false
      else
          sort.exponentBits == other.sort.exponentBits &&
              sort.significantBits == other.sort.significantBits &&
              sign == other.sign &&
              exponent == other.exponent &&
              significand == other.significand

  override fun toString() = "(fp $sign $exponent $significand)"

  fun asBitString(): String {
    check(sign is BitVecLiteral)
    check(exponent is BitVecLiteral)
    check(significand is BitVecLiteral)
    return "${sign.rawBits}${exponent.rawBits}${significand.rawBits}"
  }

  fun asFloat(): Float {
    check(sort.exponentBits == 8)
    check(sort.significantBits == 24)

    return Float.fromBits(asBitString().toUInt(2).toInt())
  }

  fun asDouble(): Double {
    check(sort.exponentBits == 11)
    check(sort.significantBits == 53)

    return Double.fromBits(asBitString().toULong(2).toLong())
  }
}

/**
 * Integer literals.
 *
 * (NUMERAL Int)
 */
class IntLiteral(val value: BigInteger) :
    Literal<IntSort>(LiteralString(value.toString()), IntSort) {
  override val theories = INTS_REALS_INTS_MARKER_SET + STRINGS_MARKER_SET

  constructor(value: Byte) : this(value.toInt().toBigInteger())

  constructor(value: Short) : this(value.toInt().toBigInteger())

  constructor(value: Int) : this(value.toBigInteger())

  constructor(value: Long) : this(value.toBigInteger())

  override fun toString(): String = value.toString()

  override fun copy(children: List<Expression<*>>): Expression<IntSort> = this

  override fun equals(other: Any?) =
      if (this === other) true else if (other !is IntLiteral) false else value == other.value
}

/**
 * Real literal.
 *
 * (NUMERAL Real) (DECIMAL Real)
 */
class RealLiteral(val value: BigDecimal) :
    Literal<RealSort>(LiteralString(value.toPlainString()), RealSort) {
  override val theories = REALS_REALS_INTS_MARKER_SET.plus(FLOATING_POINT_MARKER_SET)

  constructor(value: Byte) : this(value.toInt().toBigDecimal())

  constructor(value: Short) : this(value.toInt().toBigDecimal())

  constructor(value: Int) : this(value.toBigDecimal())

  constructor(value: Long) : this(value.toBigDecimal())

  constructor(value: BigInteger) : this(value.toBigDecimal())

  constructor(value: Float) : this(value.toBigDecimal())

  constructor(value: Double) : this(value.toBigDecimal())

  constructor(value: String) : this(value.toBigDecimal())

  override val sort: RealSort = RealSort

  override fun toString(): String = value.toPlainString()

  override fun copy(children: List<Expression<*>>): Expression<RealSort> = this

  override fun equals(other: Any?) =
      if (this === other) true else if (other !is RealLiteral) false else value == other.value
}

/**
 * [value] holds the hexadecimal unicode of the character, [character] hold the kotlin
 * representation, possible values range from #x0 to #x2FFFF and are generated by the following
 * grammar.
 *
 * ```
 * ⟨H⟩ ::= #x⟨F⟩ | #x⟨F⟩⟨F⟩ | #x⟨F⟩⟨F⟩⟨F⟩ | #x⟨F⟩⟨F⟩⟨F⟩⟨F⟩ | #x⟨2⟩⟨F⟩⟨F⟩⟨F⟩⟨F⟩
 * ⟨2⟩ ::= 0 | 1 | 2
 * ⟨F⟩ ::= ⟨2⟩ | 3 | 4 | 5 | 6 | 7 | 8 | 9
 *             | a | b | b | d | e | f
 *             | A | B | C | D | E | F
 * ```
 */
class CharLiteral(val value: String) : Literal<StringSort>(LiteralString("char"), StringSort) {
  override val theories = STRINGS_MARKER_SET

  val character = Char(Integer.parseInt(value.substring(2)))

  override fun copy(children: List<Expression<*>>): Expression<StringSort> = this

  override fun equals(other: Any?) =
      if (this === other) true
      else if (other !is CharLiteral) false else character == other.character
}

class StringLiteral(val value: String) :
    Literal<StringSort>(LiteralString("\"$value\""), StringSort) {
  override val theories = STRINGS_MARKER_SET

  // use symbol.toString here to get the unquoted string literal
  override fun toString(): String = "\"$value\""

  override fun toSMTString(quotingRule: QuotingRule, useIterative: Boolean) = toString()

  override fun toSMTString(builder: Appendable, quotingRule: QuotingRule, useIterative: Boolean) =
      builder.append(toString())

  override fun copy(children: List<Expression<*>>): Expression<StringSort> = this

  override fun equals(other: Any?) =
      if (this === other) true else if (other !is StringLiteral) false else value == other.value
}

sealed class Literal<out T : Sort>(override val symbol: LiteralString, override val sort: T) :
    Expression<T>() {

  companion object {
    @JvmStatic fun <S : Sort, T> of(mapping: SortMapping<S, T>, value: T) = mapping.create(value)
  }

  override val func = null

  override val children: List<Expression<*>> = emptyList()

  override fun toString() = symbol.toString()
}

sealed class BoolLiteral(val value: Boolean) :
    Literal<BoolSort>(LiteralString(value.toString()), BoolSort) {
  override val theories: Set<Theories>
    get() = CORE_MARKER_SET

  override fun copy(children: List<Expression<*>>) = this
}

sealed class SortMapping<S : Sort, T>(val sort: S) {
  companion object {
    // expose data objects to java via companion object
    // @JvmField allows us to use these without ".INSTANCE" in java making usage look closer to
    // kotlin
    @JvmField val BOOL = Boolean
    @JvmField val INT = Int
    @JvmField val INT8 = Int8
    @JvmField val INT16 = Int16
    @JvmField val INT32 = Int32
    @JvmField val INT64 = Int64
    @JvmField val FLOAT32 = Float32
    @JvmField val FLOAT64 = Float64
    @JvmField val REAL = Real
    @JvmField val STRING = String
  }

  abstract fun create(value: T): Literal<S>

  data object Boolean : SortMapping<BoolSort, kotlin.Boolean>(BoolSort) {
    override fun create(value: kotlin.Boolean) = if (value) True else False
  }

  data object Int8 : SortMapping<BitVecSort, Byte>(BitVecSort(8)) {
    override fun create(value: Byte) = BitVecLiteral(value, 8)
  }

  data object Int16 : SortMapping<BitVecSort, Short>(BitVecSort(16)) {
    override fun create(value: Short) = BitVecLiteral(value, 16)
  }

  data object Int32 : SortMapping<BitVecSort, kotlin.Int>(BitVecSort(32)) {
    override fun create(value: kotlin.Int) = BitVecLiteral(value, 32)
  }

  data object Int64 : SortMapping<BitVecSort, Long>(BitVecSort(64)) {
    override fun create(value: Long) = BitVecLiteral(value, 64)
  }

  data object Int : SortMapping<IntSort, BigInteger>(IntSort) {
    override fun create(value: BigInteger) = IntLiteral(value)
  }

  data object Float32 : SortMapping<FloatingPointSort, Float>(FloatingPointSort(8, 24)) {
    override fun create(value: Float) = FloatingPointLiteral(value)
  }

  data object Float64 : SortMapping<FloatingPointSort, Double>(FloatingPointSort(11, 53)) {
    override fun create(value: Double) = FloatingPointLiteral(value)
  }

  data object Real : SortMapping<RealSort, BigDecimal>(RealSort) {
    override fun create(value: BigDecimal) = RealLiteral(value)
  }

  data object String : SortMapping<StringSort, kotlin.String>(StringSort) {
    override fun create(value: kotlin.String) = StringLiteral(value)
  }
}
