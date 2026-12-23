/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Note.Main

/-!
# Gap endpoints and products

At a left-dense, right-scattered point a product belongs to the second-order class
only if one factor has zero delta derivative there. This test is also sufficient if
every right-scattered point is left-dense.
-/

@[expose] public section

open TimeScale Set Filter Topology

namespace CrdAlgebra

variable {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ}

/-- The first derivative is taken on the ambient scale, even at the last point
of the first truncation. -/
theorem zero_at_gap (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g)
    (hp : T.IsCrdDelta2 (fun s ↦ f s * g s)) (hl : T.IsLeftDense t)
    (hr : T.IsRightScattered t) : T.deltaDeriv f t = 0 ∨ T.deltaDeriv g t = 0 := by
  have ht : t ∈ T.kappaN 1 := by simpa using T.mem_kappa_of_isRightScattered hr
  let h : (T.kappaN 1).Nonempty := ⟨t, ht⟩
  have hsub : (T : Set ℝ) ∩ Iio t ⊆ (T.kappaScale 1 h : Set ℝ) := by
    intro s hs
    simpa using T.mem_kappa_of_lt hs.1 hl.mem hs.2
  have lim := (T.tendsto_mu_left_zero hl).mul
    (((hf.2 h).continuousOn t ht).mono hsub).tendsto
  have lim' := lim.mul (((hg.2 h).continuousOn t ht).mono hsub).tendsto
  have hc := ((((product_iff hf hg).mp hp h).continuousOn t ht).mono hsub).tendsto
  have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot hl.mem).mp hl
  have he := tendsto_nhds_unique hc lim'
  simpa only [zero_mul, mul_eq_zero, hr.mu_pos.ne', false_or] using he

theorem not_closed_of_gap (hl : T.IsLeftDense t) (hr : T.IsRightScattered t) :
    ¬ ProductClosed T := by
  intro h
  have hx := coordinate T
  have hz := zero_at_gap hx hx (h _ _ hx hx) hl hr
  simp only [(T.hasDeltaDerivAt_id t).deltaDeriv_eq (T.mem_kappa_of_isRightScattered hr),
    one_ne_zero, or_self] at hz

/-- On scales with only left-dense gap origins, this condition is exact, even for
infinitely many gaps. -/
theorem product_iff_at_gaps (hT : ∀ s, T.IsRightScattered s → T.IsLeftDense s)
    (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun s ↦ f s * g s) ↔
      ∀ s, T.IsRightScattered s → T.deltaDeriv f s = 0 ∨ T.deltaDeriv g s = 0 := by
  refine ⟨fun hp s hr ↦ zero_at_gap hf hg hp (hT s hr) hr, fun hz ↦ ?_⟩
  apply (product_iff hf hg).mpr
  intro h
  apply ((T.kappaScale 1 h).isCrdDelta_const (0 : ℝ)).congr
  intro s hs
  rcases T.sigma_eq_self_or_isRightScattered (T.kappaN_subset 1 hs) with he | hr
  · rw [(T.mu_eq_zero_iff s).mpr he, zero_mul, zero_mul]
  · rcases hz s hr with he | he <;> simp [he]

/-- Any subclass closed under squaring consists of multipliers on these scales. -/
theorem multiplier_iff_square (hT : ∀ s, T.IsRightScattered s → T.IsLeftDense s)
    (hf : T.IsCrdDelta2 f) :
    IsMultiplier T f ↔ T.IsCrdDelta2 (fun t ↦ f t ^ 2) := by
  simp only [sq]
  refine ⟨fun hm ↦ hm.2 f hf, fun hs ↦ ⟨hf, fun g hg ↦ ?_⟩⟩
  apply (product_iff_at_gaps hT hf hg).mpr
  intro s hr
  exact Or.inl (((product_iff_at_gaps hT hf hf).mp hs s hr).elim id id)

/-- Here the multipliers are exactly the functions that take equal values across
every gap. Equivalently, they are the members whose squares stay in the class. -/
theorem multiplier_iff_at_gaps (hT : ∀ s, T.IsRightScattered s → T.IsLeftDense s)
    (hf : T.IsCrdDelta2 f) :
    IsMultiplier T f ↔ ∀ s ∈ T, f (T.σ s) = f s := by
  constructor
  · intro hm s hs
    rcases T.sigma_eq_self_or_isRightScattered hs with he | hr
    · rw [he]
    have hz := (product_iff_at_gaps hT hf hf).mp (hm.2 f hf) s hr
    have hd := (hf.1.1 s (T.mem_kappa_of_isRightScattered hr)).hasDeltaDerivAt
    rw [hd.apply_sigma hs, hz.elim id id, smul_zero, add_zero]
  · intro he
    refine ⟨hf, fun g hg ↦ (product_iff_at_gaps hT hf hg).mpr fun s hr ↦ Or.inl ?_⟩
    have hd := (hf.1.1 s (T.mem_kappa_of_isRightScattered hr)).hasDeltaDerivAt
    have h := hd.apply_sigma hr.mem
    rw [he s hr.mem, smul_eq_mul, eq_comm, add_eq_left] at h
    exact (mul_eq_zero.mp h).resolve_left hr.mu_pos.ne'

/-- An interval ending in a jump to an isolated maximum. -/
def terminal : TimeScale :=
  ⟨Icc 0 1 ∪ {2}, isClosed_Icc.union isClosed_singleton, 1, Or.inl ⟨zero_le_one, le_rfl⟩⟩

theorem terminal_left : terminal.IsLeftDense 1 := by
  apply (terminal.isLeftDense_iff (Or.inl ⟨zero_le_one, le_rfl⟩)).mpr
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt zero_lt_one (show 1 - ε < 1 by linarith))
  exact ⟨s, Or.inl ⟨(max_lt_iff.mp hs).1.le, hs'.le⟩, (max_lt_iff.mp hs).2, hs'⟩

theorem terminal_sigma : terminal.σ 1 = 2 := by
  have h : ∃ s ∈ terminal, 1 < s := ⟨2, Or.inr rfl, one_lt_two⟩
  apply le_antisymm (terminal.sigma_le_of_lt (Or.inr rfl) one_lt_two)
  rw [terminal.sigma_eq_sInf h]
  apply le_csInf (show {s : ℝ | s ∈ terminal ∧ 1 < s}.Nonempty from ⟨2, Or.inr rfl, one_lt_two⟩)
  rintro s ⟨hs | hs, hs'⟩
  · exact (not_lt.mpr hs.2 hs').elim
  · exact le_of_eq (show s = 2 from hs).symm

theorem terminal_jump_iff {s : ℝ} : terminal.IsRightScattered s ↔ s = 1 := by
  constructor
  · rintro ⟨hs | hs, hlt⟩
    · apply hs.2.eq_or_lt.resolve_right
      intro h
      obtain ⟨u, hu, hu'⟩ := exists_between (lt_min h hlt)
      have hum : u ∈ terminal := Or.inl ⟨hs.1.trans hu.le, (lt_min_iff.mp hu').1.le⟩
      exact (not_lt.mpr (terminal.sigma_le_of_lt hum hu)) (lt_min_iff.mp hu').2
    · have hmax : IsGreatest (terminal : Set ℝ) s := by
        refine ⟨Or.inr hs, ?_⟩
        rw [show s = 2 from hs]
        rintro u (hu | hu)
        · exact hu.2.trans one_lt_two.le
        · exact le_of_eq hu
      exact (ne_of_lt hlt (terminal.sigma_eq_self_of_isGreatest hmax).symm).elim
  · rintro rfl
    exact ⟨terminal_left.mem, by rw [terminal_sigma]; exact one_lt_two⟩

/-- The derivative of the coordinate square jumps from a left limit of 2 to 3. -/
theorem terminal_square_derivative :
    let d := terminal.deltaDeriv (fun s : ℝ ↦ s ^ 2)
    Tendsto d (𝓝[(terminal : Set ℝ) ∩ Iio 1] 1) (𝓝 2) ∧ d 1 = 3 := by
  intro d
  have he : ∀ s ∈ terminal.kappa, d s = s + terminal.σ s := by
    intro s hs
    have hd := terminal.hasDeltaDerivAt_id s
    simpa only [d, sq, one_mul, mul_one] using (hd.mul hd hs.1).deltaDeriv_eq hs
  constructor
  · have hi : Tendsto (fun s : ℝ ↦ s) (𝓝[(terminal : Set ℝ) ∩ Iio 1] 1) (𝓝 1) :=
      nhdsWithin_le_nhds
    have hj := hi.add hi
    rw [one_add_one_eq_two] at hj
    apply hj.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hk := terminal.mem_kappa_of_lt hs.1 terminal_left.mem hs.2
    rw [he s hk]
    rcases terminal.sigma_eq_self_or_isRightScattered hs.1 with hj | hr
    · rw [hj]
    · exact (hs.2.ne (terminal_jump_iff.mp hr)).elim
  · rw [he 1 (terminal.mem_kappa_of_isLeftDense terminal_left), terminal_sigma]
    norm_num

theorem terminal_not_closed : ¬ ProductClosed terminal :=
  not_closed_of_gap terminal_left (terminal_jump_iff.mpr rfl)

theorem terminal_multiplier (hf : terminal.IsCrdDelta2 f) :
    IsMultiplier terminal f ↔ f 2 = f 1 := by
  have hT : ∀ s, terminal.IsRightScattered s → terminal.IsLeftDense s := by
    intro s hs
    rw [terminal_jump_iff.mp hs]
    exact terminal_left
  rw [multiplier_iff_at_gaps hT hf]
  constructor
  · intro h
    simpa only [terminal_sigma] using h 1 terminal_left.mem
  · intro h s hs
    rcases terminal.sigma_eq_self_or_isRightScattered hs with he | hr
    · rw [he]
    · rwa [terminal_jump_iff.mp hr, terminal_sigma]

/-- Recomputing graininess *after* truncation gives the wrong closure test. -/
theorem terminal_truncated_mu (h : (terminal.kappaN 1).Nonempty) :
    (terminal.kappaScale 1 h).IsCrdDelta (terminal.kappaScale 1 h).μ := by
  let S := terminal.kappaScale 1 h
  apply (S.isCrdDelta_const (0 : ℝ)).congr
  intro s hs
  apply Eq.symm
  apply (S.mu_eq_zero_iff s).mpr
  by_cases hm : IsGreatest (S : Set ℝ) s
  · exact S.sigma_eq_self_of_isGreatest hm
  have hex : ∃ u ∈ S, s < u := by
    by_contra! he
    exact hm ⟨hs, he⟩
  obtain ⟨u, hu, hsu⟩ := hex
  rw [sigma_kappaScale_eq_of_lt h hs hu hsu]
  rcases terminal.sigma_eq_self_or_isRightScattered (terminal.kappaN_subset 1 hs) with he | hr
  · exact he
  have huκ : u ∈ terminal.kappa := by rw [← terminal.kappaN_one]; exact hu
  rw [terminal_jump_iff.mp hr] at hsu
  have hu2 : u = 2 := by
    rcases huκ.1 with hi | hi
    · exact (not_lt.mpr hi.2 hsu).elim
    · exact hi
  subst u
  exfalso
  apply huκ.2
  refine ⟨⟨huκ.1, ?_⟩, ?_⟩
  · rintro v (hv | hv)
    · exact hv.2.trans one_lt_two.le
    · exact le_of_eq hv
  · intro hl
    obtain ⟨v, hv | hv, hv₁, hv₂⟩ := (terminal.isLeftDense_iff huκ.1).mp hl 1 one_pos
    · linarith [hv.2]
    · exact hv₂.ne hv

end CrdAlgebra
