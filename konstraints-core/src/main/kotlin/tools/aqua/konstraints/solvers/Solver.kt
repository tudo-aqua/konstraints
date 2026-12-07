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

package tools.aqua.konstraints.solvers

import tools.aqua.konstraints.smt.BoolSort
import tools.aqua.konstraints.smt.Expression
import tools.aqua.konstraints.smt.SMTProgram
import tools.aqua.konstraints.smt.SatStatus

enum class Solvers {
  Z3,
  CVC5,
}

interface Solver : AutoCloseable {
  companion object {
    private val priorityList = listOf(Solvers.Z3, Solvers.CVC5)
    private val defaultSolver: Solvers? =
        priorityList.fold(null as Solvers?) { solver, priority ->
          solver
              ?: when (priority) {
                Solvers.Z3 ->
                    try {
                      Z3Solver()
                      Solvers.Z3
                    } catch (_: Exception) {
                      null
                    }
                Solvers.CVC5 ->
                    try {
                      CVC5Solver()
                      Solvers.Z3
                    } catch (_: Exception) {
                      null
                    }
              }
        }

    fun getDefaultSolver(): Solver =
        when (defaultSolver) {
          Solvers.Z3 -> Z3Solver()
          Solvers.CVC5 -> CVC5Solver()
          null -> throw NoDefaultSolverAvailableException()
        }
  }

  /**
   * Solves the provided program using [this] solver.
   *
   * If [produceModel] is true this will also return a model if [program] is SAT.
   *
   * @throws TimeoutException if timeout is reached.
   */
  fun solve(program: SMTProgram, produceModel: Boolean, timeout: Long): SolverResult

  fun solve(term: Expression<BoolSort>, produceModel: Boolean, timeout: Long): SolverResult

  fun solve(terms: List<Expression<BoolSort>>, produceModel: Boolean, timeout: Long): SolverResult

  fun isSatisfiable(term: Expression<BoolSort>, timeout: Long): SatStatus

  fun isSatisfiable(terms: List<Expression<BoolSort>>, timeout: Long): SatStatus
}

class NoDefaultSolverAvailableException :
    RuntimeException("No default solver was found on the system.")
