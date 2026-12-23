/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Taylor

/-!
# Products in the second rd-continuous delta class

An extension of Bohner and Peterson, Definition 1.27 and Theorem 1.20.
We use the original graininess on the first truncation, including at its maximum.
-/

@[expose] public section

open TimeScale Set Filter Topology

namespace CrdAlgebra

variable {T : TimeScale} {f g : ℝ → ℝ}

/-- First-order regularity on the first truncation. Vacuous if the truncation is empty. -/
def OnKappa (T : TimeScale) (u : ℝ → ℝ) : Prop :=
  ∀ h : (T.kappaN 1).Nonempty, (T.kappaScale 1 h).IsCrdDelta u

/-- Closure of the real second-order class under pointwise multiplication. -/
def ProductClosed (T : TimeScale) : Prop :=
  ∀ f g : ℝ → ℝ, T.IsCrdDelta2 f → T.IsCrdDelta2 g → T.IsCrdDelta2 (fun t ↦ f t * g t)

/-- A multiplier is a member of the class whose product with every member stays in the class. -/
def IsMultiplier (T : TimeScale) (f : ℝ → ℝ) : Prop :=
  T.IsCrdDelta2 f ∧ ∀ g : ℝ → ℝ, T.IsCrdDelta2 g → T.IsCrdDelta2 (fun t ↦ f t * g t)

theorem linear (T : TimeScale) : T.IsCrdDelta (fun t : ℝ ↦ t) := by
  refine ⟨fun t _ ↦ (T.hasDeltaDerivAt_id t).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply (T.isRdContinuousAt_const (1 : ℝ) t).congr_kappa ht
  exact fun s hs ↦ ((T.hasDeltaDerivAt_id s).deltaDeriv_eq hs).symm

theorem coordinate (T : TimeScale) : T.IsCrdDelta2 (fun t : ℝ ↦ t) := by
  refine ⟨linear T, fun h ↦ ?_⟩
  apply ((T.kappaScale 1 h).isCrdDelta_const (1 : ℝ)).congr
  exact fun t ht ↦ ((T.hasDeltaDerivAt_id t).deltaDeriv_eq (T.kappaN_one ▸ ht)).symm

/-- Restricting a second-order function to the first truncation preserves first-order
regularity, even if truncation changes the jump at a left-dense point. -/
theorem restrict_first (hf : T.IsCrdDelta2 f) : OnKappa T f := by
  intro h
  let S := T.kappaScale 1 h
  have hd : ∀ t ∈ S.kappa, S.HasDeltaDerivAt f (T.deltaDeriv f t) t := by
    intro t ht
    have ht' : t ∈ T.kappaN (1 + 1) := by simpa [S] using ht
    simpa only [Nat.zero_add, iterDeltaDeriv_zero, iterDeltaDeriv_one] using
      hasDeltaDerivAt_kappaScale_iterDeltaDeriv hf.isDeltaDiffN_two h (Nat.zero_le 1) ht'
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply ((hf.2 h).isRdContinuous.isRdContinuousAt (S.kappa_subset ht)).congr_kappa ht
  exact fun s hs ↦ ((hd s hs).deltaDeriv_eq hs).symm

/-- Exact obstruction for an individual pair, with no regularity assumption on graininess. -/
theorem product_iff (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun t ↦ f t * g t) ↔
      OnKappa T (fun t ↦ T.μ t * T.deltaDeriv f t * T.deltaDeriv g t) := by
  let A := fun t ↦ T.deltaDeriv f t * g t + f t * T.deltaDeriv g t
  have ha : OnKappa T A := fun h ↦
    ((hf.2 h).mul (restrict_first hg h)).add ((restrict_first hf h).mul (hg.2 h))
  have hd : ∀ t ∈ T.kappa, T.deltaDeriv (fun s ↦ f s * g s) t =
      A t + T.μ t * T.deltaDeriv f t * T.deltaDeriv g t := by
    intro t ht
    have df := (hf.1.1 t ht).hasDeltaDerivAt
    rw [((df.mul (hg.1.1 t ht).hasDeltaDerivAt ht.1).deltaDeriv_eq ht),
      df.apply_sigma ht.1, smul_eq_mul]
    dsimp only [A]
    ring
  constructor
  · intro hp h
    apply ((hp.2 h).sub (ha h)).congr
    intro t ht
    rw [hd t (T.kappaN_one ▸ ht)]
    ring
  · intro hr
    refine ⟨hf.1.mul hg.1, fun h ↦ ?_⟩
    exact ((ha h).add (hr h)).congr fun t ht ↦ (hd t (T.kappaN_one ▸ ht)).symm

/-- Testing against the coordinate detects every multiplier. -/
theorem multiplier_iff_coordinate (hf : T.IsCrdDelta2 f) :
    IsMultiplier T f ↔ T.IsCrdDelta2 (fun t ↦ f t * t) := by
  refine ⟨fun h ↦ h.2 _ (coordinate T), fun h ↦ ⟨hf, fun g hg ↦ ?_⟩⟩
  have hm := (product_iff hf (coordinate T)).mp h
  apply (product_iff hf hg).mpr
  intro k
  apply ((hm k).mul (hg.2 k)).congr
  intro t ht
  rw [(T.hasDeltaDerivAt_id t).deltaDeriv_eq (T.kappaN_one ▸ ht), mul_one]

/-- Only the graininess-weighted derivative needs to be checked. -/
theorem multiplier_iff_mu (hf : T.IsCrdDelta2 f) :
    IsMultiplier T f ↔ OnKappa T (fun t ↦ T.μ t * T.deltaDeriv f t) := by
  rw [multiplier_iff_coordinate hf, product_iff hf (coordinate T)]
  constructor <;> intro hp h <;> apply (hp h).congr <;> intro t ht <;>
    rw [(T.hasDeltaDerivAt_id t).deltaDeriv_eq (T.kappaN_one ▸ ht), mul_one]

/-- A multiplier is equivalently a function whose forward shift has first-order
regularity on the first truncation. -/
theorem multiplier_iff_shift (hf : T.IsCrdDelta2 f) :
    IsMultiplier T f ↔ OnKappa T (fun t ↦ f (T.σ t)) := by
  rw [multiplier_iff_mu hf]
  have he : ∀ t ∈ T.kappa, f (T.σ t) = f t + T.μ t * T.deltaDeriv f t := by
    intro t ht
    exact (hf.1.1 t ht).hasDeltaDerivAt.apply_sigma ht.1
  constructor
  · intro hp h
    exact ((restrict_first hf h).add (hp h)).congr fun t ht ↦ (he t (T.kappaN_one ▸ ht)).symm
  · intro hs h
    apply ((hs h).sub (restrict_first hf h)).congr
    intro t ht
    rw [he t (T.kappaN_one ▸ ht), add_sub_cancel_left]

/-- Testing the square of the coordinate detects closure of the whole class. -/
theorem closed_iff_square (T : TimeScale) :
    ProductClosed T ↔ T.IsCrdDelta2 (fun t : ℝ ↦ t ^ 2) := by
  constructor
  · intro h
    simpa only [sq] using h _ _ (coordinate T) (coordinate T)
  · intro h f g hf hg
    have hi := (multiplier_iff_coordinate (coordinate T)).mpr (by simpa only [sq] using h)
    have hft : T.IsCrdDelta2 (fun t ↦ f t * t) :=
      (hi.2 f hf).congr fun t _ ↦ mul_comm _ _
    exact ((multiplier_iff_coordinate hf).mpr hft).2 g hg

/-- The geometric criterion uses the original graininess, restricted to the first truncation. -/
theorem closed_iff_mu (T : TimeScale) : ProductClosed T ↔ OnKappa T T.μ := by
  rw [closed_iff_square, show (fun t : ℝ ↦ t ^ 2) = (fun t ↦ t * t) from funext fun _ ↦ sq _,
    product_iff (coordinate T) (coordinate T)]
  constructor <;> intro hp h <;> apply (hp h).congr <;> intro t ht <;>
    rw [(T.hasDeltaDerivAt_id t).deltaDeriv_eq (T.kappaN_one ▸ ht), mul_one, mul_one]

theorem closed_iff_sigma (T : TimeScale) : ProductClosed T ↔ OnKappa T T.σ := by
  rw [closed_iff_mu]
  constructor
  · intro hm h
    apply ((hm h).add (linear _)).congr
    exact fun t _ ↦ sub_add_cancel (T.σ t) t
  · exact fun hs h ↦ (hs h).sub (linear _)

/-- In particular, all time scales with affine forward jump pass the test. -/
theorem closed_of_affine {a b : ℝ} (ha : ∀ t ∈ T.kappa, T.σ t = a * t + b) :
    ProductClosed T := by
  apply (closed_iff_sigma T).mpr
  intro h
  let S := T.kappaScale 1 h
  apply (((linear S).const_smul a).add (S.isCrdDelta_const b)).congr
  exact fun t ht ↦ (ha t (T.kappaN_one ▸ ht)).symm

end CrdAlgebra
