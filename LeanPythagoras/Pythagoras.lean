/-
Copyright (c) 2026 Wuschel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wuschel
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
  Pythagoras' theorem, proved in Lean 4 with Mathlib.

  The main result is `pythagoras`: in any real inner product space, if two
  vectors `x` and `y` are orthogonal (their inner product is zero), then the
  squared length of their sum equals the sum of their squared lengths:

      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2.

  The proof is done by hand, in real steps. It expands the inner product of
  `x + y` with itself into four terms, uses orthogonality to delete the two
  mixed terms, and converts the remaining self inner products back into
  squared norms. It is not a one line alias of an existing Pythagoras
  theorem from Mathlib.

  `pythagoras_points` is the same statement in the familiar form for points
  in the Euclidean plane: in a triangle `ABC` that is right angled at `B`,
  the squared distance from `A` to `C` equals the sum of the squared
  distances from `A` to `B` and from `B` to `C`.

  There is no `sorry` in this file, and `#print axioms` at the end shows that
  both theorems only depend on Lean's standard axioms.
-/

open scoped InnerProductSpace

/-- Pythagoras' theorem in a real inner product space.

If `x` and `y` are orthogonal, the squared norm of `x + y` is the sum of the
squared norms of `x` and `y`. -/
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- Orthogonality is symmetric for real inner products: if `⟪x, y⟫ = 0`
  -- then also `⟪y, x⟫ = 0`.
  have hcomm : ⟪y, x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h
  -- Expand the inner product of `x + y` with itself into four terms.
  have expand : ⟪x + y, x + y⟫_ℝ
      = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  -- The squared norm of a vector is its inner product with itself, so
  -- replace `‖x + y‖ ^ 2` by the expansion, delete the two mixed terms
  -- with orthogonality, and turn the remaining terms back into norms.
  rw [← real_inner_self_eq_norm_sq (x + y), expand, h, hcomm,
    real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y]
  ring

/-- Pythagoras' theorem for points in the Euclidean plane.

In a triangle `ABC` with a right angle at `B`, the squared distance from `A`
to `C` (the hypotenuse) equals the sum of the squared distances from `A` to
`B` and from `B` to `C`. -/
theorem pythagoras_points {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪A - B, C - B⟫_ℝ = 0) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  -- Distances are norms of differences.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  -- The side `A - C` is the sum of the two legs `A - B` and `B - C`.
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  -- The legs are orthogonal too: `B - C` is the negative of `C - B`.
  have h2 : ⟪A - B, B - C⟫_ℝ = 0 := by
    have hneg : B - C = -(C - B) := by abel
    rw [hneg, inner_neg_right, h, neg_zero]
  -- Apply the vector version, and note that `‖B - C‖ = ‖C - B‖`.
  have h3 := pythagoras (x := A - B) (y := B - C) h2
  rw [h3, norm_sub_rev B C]

/-- A concrete check: the 3-4-5 triangle. The vector `(3, 4)` has squared
length `9 + 16 = 25`. -/
example : ‖(WithLp.toLp 2 ![3, 4] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 25 := by
  rw [EuclideanSpace.norm_eq]
  have h : (∑ i, ‖(WithLp.toLp 2 ![3, 4] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2)
      = 25 := by
    rw [Fin.sum_univ_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [h, Real.sq_sqrt (by norm_num)]

#print axioms pythagoras
#print axioms pythagoras_points
