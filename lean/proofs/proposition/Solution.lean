import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-- The number of faces of a given dimension. -/
noncomputable def m778_f {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) : ℕ :=
  (faces778 S k).card

open Finset

/-- Every segment in the set can be extended a little at its first point. -/
def m778_RelOpen {d : ℕ} (C : Set (Pt778 d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ e : ℝ, 0 < e ∧ x + e • (x - y) ∈ C

theorem m778_shrink {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) {z v : Pt778 d} {e t : ℝ}
    (hz : z ∈ C) (hv : z + e • v ∈ C) (ht : 0 ≤ t) (hte : t ≤ e) : z + t • v ∈ C := by
  rcases eq_or_lt_of_le (ht.trans hte) with h | h
  · have : t = 0 := by linarith
    simpa [this] using hz
  · have h1 : 0 ≤ t / e := by positivity
    have h2 : t / e ≤ 1 := (div_le_one h).2 hte
    have h3 := hC hz hv (sub_nonneg.2 h2) h1 (by ring)
    convert h3 using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ h.ne']

/-- A relatively open convex set absorbs its directions at each of its points. -/
theorem m778_absorb {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) (ho : m778_RelOpen C) {z : Pt778 d}
    (hz : z ∈ C) {v : Pt778 d} (hv : v ∈ vectorSpan ℝ C) :
    ∃ e : ℝ, 0 < e ∧ z + e • v ∈ C ∧ z + e • (-v) ∈ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨e, he, h⟩ := ho z hz y hy
    refine ⟨min e 1, lt_min he one_pos, ?_, ?_⟩
    · refine m778_shrink hC (e := 1) hz ?_ (le_min he.le zero_le_one) (min_le_right _ _)
      simpa using hy
    · refine m778_shrink hC (e := e) hz ?_ (le_min he.le zero_le_one) (min_le_left _ _)
      simpa using h
  | zero => exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
  | add u v _ _ hu hv =>
    obtain ⟨e, he, h1, h2⟩ := hu
    obtain ⟨e', he', h3, h4⟩ := hv
    have hm : 0 < min e e' := lt_min he he'
    have key : ∀ a b : Pt778 d, z + e • a ∈ C → z + e' • b ∈ C →
        z + (min e e' / 2) • (a + b) ∈ C := by
      intro a b ha hb
      have h5 := hC (m778_shrink hC hz ha hm.le (min_le_left _ _))
        (m778_shrink hC hz hb hm.le (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h5 using 1
      module
    refine ⟨min e e' / 2, by positivity, key u v h1 h3, ?_⟩
    rw [neg_add]
    exact key _ _ h2 h4
  | smul a v _ hv =>
    obtain ⟨e, he, h1, h2⟩ := hv
    rcases lt_trichotomy a 0 with h | h | h
    · refine ⟨e / (-a), div_pos he (neg_pos.2 h), ?_, ?_⟩
      · convert h2 using 2
        rw [smul_smul, smul_neg, ← neg_smul]
        congr 1
        have : a ≠ 0 := h.ne
        rw [div_neg, neg_mul, div_mul_cancel₀ _ this]
      · convert h1 using 2
        rw [← neg_smul, smul_smul]
        congr 1
        exact div_mul_cancel₀ _ (neg_ne_zero.2 h.ne)
    · subst h
      exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
    · refine ⟨e / a, div_pos he h, ?_, ?_⟩
      · convert h1 using 2
        rw [smul_smul, div_mul_cancel₀ _ h.ne']
      · convert h2 using 2
        rw [← smul_neg, smul_smul, div_mul_cancel₀ _ h.ne']

/-- The points with a given coordinate. -/
def m778_slice {d : ℕ} (C : Set (Pt778 d)) (m : Fin d) (c : ℝ) : Set (Pt778 d) := {x | x ∈ C ∧ x m = c}

/-- Bounded convex sets that are compact or relatively open. -/
structure m778_Good {d : ℕ} (b : Bool) (C : Set (Pt778 d)) : Prop where
  convex : Convex ℝ C
  bounded : ∃ R : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ R
  compact : b = true → IsCompact C
  relopen : b = false → m778_RelOpen C

theorem m778_slice_good {d : ℕ} {b : Bool} {C : Set (Pt778 d)} (h : m778_Good b C) (m : Fin d) (c : ℝ) :
    m778_Good b (m778_slice C m c) where
  convex := by
    intro x hx y hy s t hs ht hst
    refine ⟨h.convex hx.1 hy.1 hs ht hst, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, ← add_mul, hst, one_mul]
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun x hx => hR x hx.1⟩
  compact := fun hb =>
    (h.compact hb).inter_right (isClosed_eq (continuous_apply m) continuous_const)
  relopen := by
    intro hb x hx y hy
    obtain ⟨e, he, h1⟩ := h.relopen hb x hx.1 y hy.1
    refine ⟨e, he, h1, ?_⟩
    simp [hx.2, hy.2]

open Classical in
/-- The Euler characteristic of a set of one of the two kinds. -/
noncomputable def m778_chi {d : ℕ} (b : Bool) (C : Set (Pt778 d)) : ℤ :=
  if C = ∅ then 0 else if b = true then 1 else (-1) ^ Module.finrank ℝ (vectorSpan ℝ C)

theorem m778_chi_empty {d : ℕ} (b : Bool) : m778_chi b (∅ : Set (Pt778 d)) = 0 := by simp [m778_chi]

theorem m778_chi_true {d : ℕ} {C : Set (Pt778 d)} (h : C.Nonempty) : m778_chi true C = 1 := by
  simp [m778_chi, h.ne_empty]

theorem m778_chi_false {d : ℕ} {C : Set (Pt778 d)} (h : C.Nonempty) :
    m778_chi false C = (-1) ^ Module.finrank ℝ (vectorSpan ℝ C) := by
  simp [m778_chi, h.ne_empty]

/-- A slice in a direction that varies loses one dimension. -/
theorem m778_slice_dim {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) (ho : m778_RelOpen C) {m : Fin d}
    {x y : Pt778 d} (hx : x ∈ C) (hy : y ∈ C) (hxy : x m ≠ y m) {c : ℝ}
    (hs : (m778_slice C m c).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ C) = Module.finrank ℝ (vectorSpan ℝ (m778_slice C m c)) + 1 := by
  obtain ⟨z, hz⟩ := hs
  set W := vectorSpan ℝ C with hW
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj m : Pt778 d →ₗ[ℝ] ℝ).domRestrict W
  have hφ : LinearMap.range φ = ⊤ := by
    have h1 : y - x ∈ W := vsub_mem_vectorSpan ℝ hy hx
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / (y m - x m)) • ⟨y - x, h1⟩, ?_⟩
    have h2 : y m - x m ≠ 0 := sub_ne_zero.2 hxy.symm
    simp [φ, LinearMap.domRestrict_apply, div_mul_cancel₀ _ h2]
  have hker : vectorSpan ℝ (m778_slice C m c) = (LinearMap.ker φ).map W.subtype := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      refine Submodule.mem_map.2 ⟨⟨p - q, vsub_mem_vectorSpan ℝ hp.1 hq.1⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [φ, LinearMap.domRestrict_apply, hp.2, hq.2]
    · rintro v hv
      obtain ⟨⟨v, hvW⟩, hv0, rfl⟩ := Submodule.mem_map.1 hv
      rw [LinearMap.mem_ker] at hv0
      have hv0 : v m = 0 := by simpa [φ, LinearMap.domRestrict_apply] using hv0
      obtain ⟨e, he, h1, -⟩ := m778_absorb hC ho hz.1 hvW
      have h2 : z + e • v ∈ m778_slice C m c := ⟨h1, by simp [hv0, hz.2]⟩
      have h3 := vsub_mem_vectorSpan ℝ h2 hz
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      have h4 := Submodule.smul_mem _ e⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at h4
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, finrank_top, Module.finrank_self] at h1
  rw [hker, Submodule.finrank_map_subtype_eq]
  omega

theorem m778_between {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) {p q : Pt778 d} (hp : p ∈ C)
    (hq : q ∈ C) {m : Fin d} {c : ℝ} (h1 : p m ≤ c) (h2 : c ≤ q m) : (m778_slice C m c).Nonempty := by
  rcases eq_or_lt_of_le h1 with h | h
  · exact ⟨p, hp, h⟩
  · have h3 : 0 < q m - p m := by linarith
    refine ⟨((q m - c) / (q m - p m)) • p + ((c - p m) / (q m - p m)) • q,
      hC hp hq (div_nonneg (by linarith) h3.le) (div_nonneg (by linarith) h3.le) ?_, ?_⟩
    · field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The characteristic of a set is the sum of the jumps of the characteristics of its slices. -/
theorem m778_jumps {d : ℕ} {b : Bool} {C : Set (Pt778 d)} (h : m778_Good b C) (m : Fin d) :
    ∃ X₀ : Finset ℝ, ∀ X : Finset ℝ, X₀ ⊆ X → ∀ e : ℝ, 0 < e →
      (∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y) →
      ∑ c ∈ X, (m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e))) = m778_chi b C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun X _ e _ _ => ?_⟩
    have : ∀ c, m778_slice (∅ : Set (Pt778 d)) m c = ∅ := fun c => by ext x; simp [m778_slice]
    simp [this, m778_chi_empty]
  -- it suffices to find one jump
  have jump : ∀ (a : ℝ) (X : Finset ℝ) (e : ℝ), a ∈ X →
      (∀ c ∈ X, m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e)) = if c = a then m778_chi b C else 0) →
      ∑ c ∈ X, (m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e))) = m778_chi b C := by
    intro a X e ha hX
    rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq' X a, ite_eq_left ha]
  have hempty : ∀ c, ¬ (m778_slice C m c).Nonempty → m778_chi b (m778_slice C m c) = 0 := by
    intro c hc
    rw [Set.not_nonempty_iff_eq_empty.1 hc, m778_chi_empty]
  cases b with
  | true =>
    have hcomp := h.compact rfl
    obtain ⟨p, hp, hpm⟩ := hcomp.exists_isMinOn hne (continuous_apply m).continuousOn
    obtain ⟨q, hq, hqm⟩ := hcomp.exists_isMaxOn hne (continuous_apply m).continuousOn
    have hiff : ∀ c, (m778_slice C m c).Nonempty ↔ p m ≤ c ∧ c ≤ q m := by
      intro c
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hpm hz, hqm hz⟩
      · rintro ⟨h1, h2⟩
        exact m778_between h.convex hp hq h1 h2
    have hv : ∀ c, m778_chi true (m778_slice C m c) = if p m ≤ c ∧ c ≤ q m then 1 else 0 := by
      intro c
      split_ifs with hc
      · exact m778_chi_true ((hiff c).2 hc)
      · exact hempty c fun h' => hc ((hiff c).1 h')
    refine ⟨{p m, q m}, fun X hX e he hgap => jump (q m) X e (hX (by simp)) fun c hc => ?_⟩
    have hpX : p m ∈ X := hX (by simp)
    have hqX : q m ∈ X := hX (by simp)
    have hpq : p m ≤ q m := hpm hq
    rw [hv, hv, m778_chi_true hne]
    rcases lt_trichotomy c (q m) with h1 | h1 | h1
    · have h2 := hgap c hc _ hqX h1
      rw [ite_eq_right (c := c = q m) h1.ne]
      rcases lt_or_ge c (p m) with h3 | h3
      · have h4 := hgap c hc _ hpX h3
        rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · rw [ite_eq_left ⟨h3, h1.le⟩, ite_eq_left ⟨by linarith, h2.le⟩]
        rfl
    · subst h1
      rw [ite_eq_left ⟨hpq, le_rfl⟩, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (c := c = q m) h1.ne', ite_eq_right (by rintro ⟨-, h⟩; linarith),
        ite_eq_right (by rintro ⟨-, h⟩; linarith)]
      rfl
  | false =>
    have ho := h.relopen rfl
    by_cases hconst : ∀ x ∈ C, ∀ y ∈ C, x m = y m
    · obtain ⟨p, hp⟩ := hne
      have hs : m778_slice C m (p m) = C := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hconst x hx p hp⟩⟩
      have hs' : ∀ c, c ≠ p m → m778_chi false (m778_slice C m c) = 0 := by
        intro c hc
        refine hempty c ?_
        rintro ⟨x, hx, rfl⟩
        exact hc (hconst x hx p hp)
      refine ⟨{p m}, fun X hX e he hgap => jump (p m) X e (hX (by simp)) fun c hc => ?_⟩
      have hpX : p m ∈ X := hX (by simp)
      have h1 : c + e ≠ p m := by
        rcases lt_trichotomy c (p m) with h1 | h1 | h1
        · exact (hgap c hc _ hpX h1).ne
        · intro h; linarith
        · intro h; linarith
      rw [hs' _ h1, sub_zero]
      split_ifs with h2
      · rw [h2, hs]
      · exact hs' c h2
    · push Not at hconst
      obtain ⟨x, hx, y, hy, hxy⟩ := hconst
      obtain ⟨R, hR⟩ := h.bounded
      set I : Set ℝ := (fun z : Pt778 d => z m) '' C with hI
      have hIne : I.Nonempty := hne.image _
      have hIb : BddBelow I := ⟨-R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).1⟩
      have hIa : BddAbove I := ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).2⟩
      have hiff : ∀ c, (m778_slice C m c).Nonempty ↔ sInf I < c ∧ c < sSup I := by
        intro c
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ : ∃ w ∈ C, w m ≠ z m := by
            by_cases h1 : x m = z m
            · exact ⟨y, hy, fun h2 => hxy (h1.trans h2.symm)⟩
            · exact ⟨x, hx, h1⟩
          obtain ⟨e, he, h1, h2⟩ := m778_absorb h.convex ho hz (vsub_mem_vectorSpan ℝ hw hz)
          have h3 := csInf_le hIb ⟨_, h1, rfl⟩
          have h4 := csInf_le hIb ⟨_, h2, rfl⟩
          have h5 := le_csSup hIa ⟨_, h1, rfl⟩
          have h6 := le_csSup hIa ⟨_, h2, rfl⟩
          simp only [vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
            smul_eq_mul] at h3 h4 h5 h6
          rcases lt_or_gt_of_ne hwz with h7 | h7
          · have h8 : 0 < e * (z m - w m) := mul_pos he (by linarith)
            constructor <;> nlinarith
          · have h8 : 0 < e * (w m - z m) := mul_pos he (by linarith)
            constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hIne h1
          obtain ⟨_, ⟨q, hq, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hIne h2
          exact m778_between h.convex hp hq h3.le h4.le
      have hv : ∀ c, m778_chi false (m778_slice C m c) =
          if sInf I < c ∧ c < sSup I then -m778_chi false C else 0 := by
        intro c
        split_ifs with hc
        · have h1 := (hiff c).2 hc
          rw [m778_chi_false h1, m778_chi_false hne, m778_slice_dim h.convex ho hx hy hxy h1, pow_succ]
          ring
        · exact hempty c fun h' => hc ((hiff c).1 h')
      have hlt : sInf I < sSup I := by
        have := (hiff (x m)).1 ⟨x, hx, rfl⟩
        exact this.1.trans this.2
      refine ⟨{sInf I, sSup I}, fun X hX e he hgap => jump (sInf I) X e (hX (by simp))
        fun c hc => ?_⟩
      have hpX : sInf I ∈ X := hX (by simp)
      have hqX : sSup I ∈ X := hX (by simp)
      rw [hv, hv]
      rcases lt_trichotomy c (sInf I) with h1 | h1 | h1
      · have h2 := hgap c hc _ hpX h1
        rw [ite_eq_right (c := c = sInf I) h1.ne, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · have h2 := hgap c hc _ hqX (h1 ▸ hlt)
        rw [ite_eq_left (c := c = sInf I) h1, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_left ⟨by linarith, h2⟩]
        ring
      · rw [ite_eq_right (c := c = sInf I) h1.ne']
        rcases lt_or_ge c (sSup I) with h3 | h3
        · have h2 := hgap c hc _ hqX h3
          rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨by linarith, h2⟩, sub_self]
        · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith)]
          rfl

theorem m778_exists_gap (X : Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y := by
  classical
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 < p.2) →
      ∃ e : ℝ, 0 < e ∧ ∀ p ∈ P, p.1 + e < p.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert q P _ ih =>
      intro hP
      obtain ⟨e, he, h⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hq := hP q (Finset.mem_insert_self _ _)
      refine ⟨min e ((q.2 - q.1) / 2), lt_min he (by linarith), fun p hp => ?_⟩
      have h1 := min_le_left e ((q.2 - q.1) / 2)
      have h2 := min_le_right e ((q.2 - q.1) / 2)
      rcases Finset.mem_insert.1 hp with rfl | hp
      · linarith
      · linarith [h p hp]
  obtain ⟨e, he, h⟩ := key ((X ×ˢ X).filter fun p => p.1 < p.2) (by simp)
  exact ⟨e, he, fun x hx y hy hxy => h (x, y) (by simp [hx, hy, hxy])⟩

open Classical in
/-- A linear relation between indicators gives the same relation between characteristics. -/
theorem m778_chi_relation {d : ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → Bool) (m : ℕ) :
    ∀ C : ι → Set (Pt778 d), (∀ i, m778_Good (b i) (C i)) →
      (∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, ∀ k : Fin d, m ≤ k.val → x k = y k) →
      (∀ x, ∑ i, (if x ∈ C i then e i else 0) = 0) → ∑ i, e i * m778_chi (b i) (C i) = 0 := by
  induction m with
  | zero =>
    intro C _ hagree hsum
    by_cases hne : ∃ i, (C i).Nonempty
    · obtain ⟨i₀, p, hp⟩ := hne
      rw [← hsum p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (C i).eq_empty_or_nonempty with h | h
      · rw [h, m778_chi_empty]
        simp
      · have h1 : C i = {p} := by
          obtain ⟨q, hq⟩ := h
          ext x
          constructor
          · intro hx
            exact funext fun k => hagree i i₀ x hx p hp k (Nat.zero_le _)
          · rintro rfl
            have : x = q := funext fun k => hagree i₀ i x hp q hq k (Nat.zero_le _)
            exact this ▸ hq
        rw [h1]
        have h2 : m778_chi (b i) ({p} : Set (Pt778 d)) = 1 := by
          cases b i with
          | true => exact m778_chi_true (Set.singleton_nonempty p)
          | false => rw [m778_chi_false (Set.singleton_nonempty p), vectorSpan_singleton, finrank_bot,
              pow_zero]
        simp [h2]
    · push Not at hne
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hne i, m778_chi_empty, mul_zero]
  | succ m ih =>
    intro C hgood hagree hsum
    by_cases hm : m < d
    · have hzero : ∀ c, ∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) = 0 := by
        intro c
        refine ih (fun i => m778_slice (C i) ⟨m, hm⟩ c) (fun i => m778_slice_good (hgood i) _ c) ?_ ?_
        · intro i j x hx y hy k hk
          rcases eq_or_lt_of_le hk with h | h
          · have : k = ⟨m, hm⟩ := Fin.ext h.symm
            rw [this, hx.2, hy.2]
          · exact hagree i j x hx.1 y hy.1 k h
        · intro x
          by_cases hx : x ⟨m, hm⟩ = c
          · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum x)
            simp [m778_slice, hx]
          · simp [m778_slice, hx]
      choose X₀ hX₀ using fun i => m778_jumps (hgood i) ⟨m, hm⟩
      obtain ⟨δ, hδ, hgap⟩ := m778_exists_gap (Finset.univ.biUnion X₀)
      have h1 : ∀ i, m778_chi (b i) (C i) = ∑ c ∈ Finset.univ.biUnion X₀,
          (m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) - m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ (c + δ))) :=
        fun i => (hX₀ i _ (Finset.subset_biUnion_of_mem X₀ (Finset.mem_univ i)) δ hδ hgap).symm
      calc ∑ i, e i * m778_chi (b i) (C i)
          = ∑ c ∈ Finset.univ.biUnion X₀,
            (∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) -
              ∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ (c + δ))) := by
            simp only [← Finset.sum_sub_distrib, ← mul_sub]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [h1 i, Finset.mul_sum]
        _ = 0 := by simp [hzero]
    · exact ih C hgood (fun i j x hx y hy k hk => absurd k.isLt (by omega)) hsum

/-- Nonnegative weights on `T` with sum one that represent `x`. -/
def m778_Rep {d : ℕ} (T : Finset (Pt778 d)) (x : Pt778 d) (w : Pt778 d → ℝ) : Prop :=
  (∀ t ∈ T, 0 ≤ w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x

/-- The relative interior of the convex hull: all weights are positive. -/
def m778_ri {d : ℕ} (T : Finset (Pt778 d)) : Set (Pt778 d) :=
  {x | ∃ w : Pt778 d → ℝ, (∀ t ∈ T, 0 < w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x}

theorem m778_mem_hull_iff {d : ℕ} {T : Finset (Pt778 d)} {x : Pt778 d} :
    x ∈ convexHull ℝ (T : Set (Pt778 d)) ↔ ∃ w, m778_Rep T x w := by
  rw [Finset.mem_convexHull']
  rfl

theorem m778_rep_mix {d : ℕ} {T : Finset (Pt778 d)} {x y : Pt778 d} {v w : Pt778 d → ℝ}
    (hv : m778_Rep T x v) (hw : m778_Rep T y w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    m778_Rep T (a • x + b • y) (fun t => a * v t + b * w t) := by
  refine ⟨fun t ht => add_nonneg (mul_nonneg ha (hv.1 t ht)) (mul_nonneg hb (hw.1 t ht)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.2.1, hw.2.1, mul_one, mul_one,
      hab]
  · rw [← hv.2.2, ← hw.2.2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [add_smul, smul_smul, smul_smul]

theorem m778_ri_mix {d : ℕ} {T : Finset (Pt778 d)} {x y : Pt778 d} (hx : x ∈ m778_ri T)
    (hy : y ∈ convexHull ℝ (T : Set (Pt778 d))) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • x + b • y ∈ m778_ri T := by
  obtain ⟨v, hv, hv1, hvx⟩ := hx
  obtain ⟨w, hw⟩ := m778_mem_hull_iff.1 hy
  have h := m778_rep_mix (v := v) ⟨fun t ht => (hv t ht).le, hv1, hvx⟩ hw ha.le hb hab
  exact ⟨_, fun t ht => add_pos_of_pos_of_nonneg (mul_pos ha (hv t ht))
    (mul_nonneg hb (hw.1 t ht)), h.2⟩

theorem m778_ri_subset {d : ℕ} (T : Finset (Pt778 d)) : m778_ri T ⊆ convexHull ℝ (T : Set (Pt778 d)) := by
  rintro x ⟨w, hw, h⟩
  exact m778_mem_hull_iff.2 ⟨w, fun t ht => (hw t ht).le, h⟩

theorem m778_ri_nonempty {d : ℕ} {T : Finset (Pt778 d)} (h : T.Nonempty) : (m778_ri T).Nonempty := by
  have h1 : (0 : ℝ) < T.card := by exact_mod_cast h.card_pos
  refine ⟨_, fun _ => (T.card : ℝ)⁻¹, fun _ _ => inv_pos.2 h1, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1.ne']

theorem m778_ri_relopen {d : ℕ} (T : Finset (Pt778 d)) : m778_RelOpen (m778_ri T) := by
  rintro x ⟨v, hv, hv1, rfl⟩ y ⟨w, hw, hw1, rfl⟩
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h] at hv1
    · exact h
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image v hne
  have h0 := hv t₀ ht₀
  refine ⟨v t₀, h0, fun t => v t + v t₀ * (v t - w t), fun t ht => ?_, ?_, ?_⟩
  · have h1 : w t ≤ 1 := hw1 ▸ Finset.single_le_sum (fun s hs => (hw s hs).le) ht
    have h2 := hmin t ht
    have h3 := mul_pos h0 (hv t ht)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv1, hw1]
    ring
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    module

theorem m778_hull_bounded {d : ℕ} (T : Finset (Pt778 d)) :
    ∃ R : ℝ, ∀ x ∈ convexHull ℝ (T : Set (Pt778 d)), ∀ i, |x i| ≤ R := by
  have h := isBounded_convexHull.2 (T.finite_toSet.isBounded)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
  exact ⟨R, fun x hx i => (norm_le_pi_norm x i).trans (hR x hx)⟩

theorem m778_ri_good {d : ℕ} (T : Finset (Pt778 d)) : m778_Good false (m778_ri T) where
  convex := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    · exact m778_ri_mix hx (m778_ri_subset T hy) h hb hab
  bounded := by
    obtain ⟨R, hR⟩ := m778_hull_bounded T
    exact ⟨R, fun x hx => hR x (m778_ri_subset T hx)⟩
  compact := by simp
  relopen := fun _ => m778_ri_relopen T

theorem m778_hull_good {d : ℕ} (T : Finset (Pt778 d)) :
    m778_Good true (convexHull ℝ (T : Set (Pt778 d))) where
  convex := convex_convexHull ℝ _
  bounded := m778_hull_bounded T
  compact := fun _ => T.finite_toSet.isCompact_convexHull ℝ
  relopen := by simp

theorem m778_span_ri {d : ℕ} (T : Finset (Pt778 d)) :
    vectorSpan ℝ (m778_ri T) = vectorSpan ℝ (T : Set (Pt778 d)) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ (m778_ri_subset T hp))
      (convexHull_subset_affineSpan _ (m778_ri_subset T hq))
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨s, hs, t, ht, rfl⟩
    obtain ⟨c, hc⟩ := m778_ri_nonempty ⟨s, hs⟩
    have key : ∀ u ∈ T, (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • u ∈ m778_ri T := fun u hu =>
      m778_ri_mix hc (subset_convexHull ℝ _ hu) (by norm_num) (by norm_num) (by norm_num)
    have h := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ (key s hs) (key t ht))
    have e : s - t = (2 : ℝ) • (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • s) -
        ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • t)) := by module
    change s - t ∈ vectorSpan ℝ (m778_ri T)
    rw [e]
    exact h

/-- Every point of the hull is in the relative interior of a face. -/
theorem m778_exists_face {d : ℕ} {S : Finset (Pt778 d)} {x : Pt778 d}
    (hx : x ∈ convexHull ℝ (S : Set (Pt778 d))) : ∃ T, T ⊆ S ∧ supporting778 S T ∧ x ∈ m778_ri T := by
  classical
  obtain ⟨w₀, hw₀⟩ := m778_mem_hull_iff.1 hx
  set T := S.filter fun t => ∃ w, m778_Rep S x w ∧ 0 < w t with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hzero : ∀ w, m778_Rep S x w → ∀ t ∈ S, t ∉ T → w t = 0 := by
    intro w hw t ht htT
    by_contra h
    exact htT (Finset.mem_filter.2 ⟨ht, w, hw, lt_of_le_of_ne (hw.1 t ht) (Ne.symm h)⟩)
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∑ t ∈ S, w₀ t = 0 := Finset.sum_eq_zero fun t ht => hzero w₀ hw₀ t ht (by simp [h])
    rw [hw₀.2.1] at h1
    exact one_ne_zero h1
  -- one representation that uses all of `T`
  have hall : ∀ U : Finset (Pt778 d), U ⊆ T → ∃ w, m778_Rep S x w ∧ ∀ t ∈ U, 0 < w t := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨w₀, hw₀, by simp⟩
    | insert s U _ ih =>
      intro hU
      obtain ⟨v, hv, hvU⟩ := ih fun t ht => hU (Finset.mem_insert_of_mem ht)
      obtain ⟨-, w, hw, hws⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self s U))
      have h3 := m778_rep_mix hv hw (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x by module] at h3
      refine ⟨_, h3, ?_⟩
      intro t ht
      have h1 := hv.1 t (hTS (hU ht))
      have h2 := hw.1 t (hTS (hU ht))
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have := hws; positivity
      · have := hvU t ht; positivity
  obtain ⟨w, hw, hwT⟩ := hall T subset_rfl
  have hxT : x ∈ m778_ri T := by
    refine ⟨w, hwT, ?_, ?_⟩
    · rw [← hw.2.1]
      exact Finset.sum_subset hTS fun t ht htT => hzero w hw t ht htT
    · rw [← hw.2.2]
      refine Finset.sum_subset hTS fun t ht htT => ?_
      rw [hzero w hw t ht htT, zero_smul]
  refine ⟨T, hTS, ⟨hne, ?_⟩, hxT⟩
  set V := vectorSpan ℝ (m778_ri T) with hV
  have hTV : ∀ t ∈ T, t - x ∈ V := by
    intro t ht
    have h1 := m778_ri_mix hxT (subset_convexHull ℝ _ ht) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ h1 hxT)
    convert h2 using 1
    simp only [vsub_eq_sub]
    module
  let A : Set (Pt778 d) := convexHull ℝ ((S \ T : Finset (Pt778 d)) : Set (Pt778 d))
  let B : Set (Pt778 d) := {z | z - x ∈ V}
  have hA : IsCompact A := (S \ T).finite_toSet.isCompact_convexHull ℝ
  have hBc : Convex ℝ B := by
    intro y hy z hz a b _ _ hab
    have h1 := V.add_mem (V.smul_mem a hy) (V.smul_mem b hz)
    change a • y + b • z - x ∈ V
    convert h1 using 1
    rw [show a = 1 - b by linarith]
    module
  have hBcl : IsClosed B :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    obtain ⟨c, hc0, hc1, hcy⟩ := m778_mem_hull_iff.1 hyA
    obtain ⟨e, he, -, h2⟩ := m778_absorb (m778_ri_good T).convex (m778_ri_relopen T) hxT hyB
    obtain ⟨v, hv0, hv1, hvx⟩ := h2
    -- extend both by zero to `S`
    have hc' : m778_Rep S y (fun t => if t ∈ T then 0 else c t) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact hc0 t (Finset.mem_sdiff.2 ⟨ht, h⟩)
      · rw [← hc1, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_right (Finset.mem_sdiff.1 ht).2
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
      · rw [← hcy, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_right (Finset.mem_sdiff.1 ht).2]
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
    have hv' : m778_Rep S (x + e • (-(y - x))) (fun t => if t ∈ T then v t else 0) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact (hv0 t h).le
        · exact le_rfl
      · rw [← hv1, ← Finset.sum_subset hTS]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_left ht
        · intro t _ h
          simp [h]
      · rw [← hvx, ← Finset.sum_subset hTS]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_left ht]
        · intro t _ h
          simp [h]
    have h1e : 0 < 1 + e := by linarith
    have hmix := m778_rep_mix hv' hc' (a := 1 / (1 + e)) (b := e / (1 + e)) (by positivity)
      (by positivity) (by field_simp)
    have hxx : (1 / (1 + e)) • (x + e • (-(y - x))) + (e / (1 + e)) • y = x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [hxx] at hmix
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ S \ T, 0 < c t := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hc1] at this
      linarith
    have h3 := hzero _ hmix t (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2
    simp only [(Finset.mem_sdiff.1 ht).2, ite_false, mul_zero, zero_add] at h3
    have h4 : 0 < e / (1 + e) * c t := by positivity
    exact h4.ne' h3
  obtain ⟨L, u, v, hLA, huv, hLB⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) hA hBc hBcl hdisj
  have hLV : ∀ z ∈ V, L z = 0 := by
    intro z hz
    by_contra h
    have h1 := hLB (x + ((v - L x) / L z) • z) (by
      change x + ((v - L x) / L z) • z - x ∈ V
      rw [add_sub_cancel_left]
      exact V.smul_mem _ hz)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
    linarith
  have hLT : ∀ t ∈ T, L t = L x := by
    intro t ht
    have := hLV _ (hTV t ht)
    rw [map_sub] at this
    linarith
  have hLS : ∀ t ∈ S, t ∉ T → L t < L x := by
    intro t ht htT
    have h1 := hLA t (subset_convexHull ℝ _ (by simp [ht, htT]))
    have h2 := hLB x (by change x - x ∈ V; rw [sub_self]; exact V.zero_mem)
    linarith
  refine ⟨L.toLinearMap, L x, fun t ht => ?_, fun t ht => ⟨fun h => hLT t h, fun h => ?_⟩⟩
  · by_cases h : t ∈ T
    · exact (hLT t h).le
    · exact (hLS t ht h).le
  · by_contra h'
    exact (hLS t ht h').ne h

theorem m778_face_subset_of_mem {d : ℕ} {S T U : Finset (Pt778 d)} (hT : supporting778 S T) (hTS : T ⊆ S)
    (hUS : U ⊆ S) {x : Pt778 d} (hxT : x ∈ m778_ri T) (hxU : x ∈ m778_ri U) : U ⊆ T := by
  obtain ⟨-, L, a, hL, hLT⟩ := hT
  obtain ⟨v, -, hv1, hvx⟩ := hxT
  obtain ⟨w, hw, hw1, hwx⟩ := hxU
  have h1 : L x = a := by
    rw [← hvx, map_sum]
    calc ∑ t ∈ T, L (v t • t) = ∑ t ∈ T, v t * a := Finset.sum_congr rfl fun t ht => by
          rw [map_smul, smul_eq_mul, (hLT t (hTS ht)).1 ht]
      _ = a := by rw [← Finset.sum_mul, hv1, one_mul]
  have h2 : ∑ t ∈ U, w t * (a - L t) = 0 := by
    have h3 : ∑ t ∈ U, w t * L t = a := by
      rw [← h1, ← hwx, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, h3, one_mul, sub_self]
  intro t ht
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hw t ht).le (sub_nonneg.2 (hL t (hUS ht)))).1 h2 t ht
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (hw t ht).ne'
  · exact (hLT t (hUS ht)).2 (by linarith)

open Classical in
/-- Euler's relation for all nonempty faces, the whole set included. -/
theorem m778_euler {d : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset.filter (fun T => supporting778 S T), (-1 : ℤ) ^ dim778 T = 1 := by
  set Φ := S.powerset.filter (fun T => supporting778 S T) with hΦ
  have hmem : ∀ T, T ∈ Φ ↔ T ⊆ S ∧ supporting778 S T := by
    intro T
    simp only [hΦ, Finset.mem_filter, Finset.mem_powerset]
  have h := m778_chi_relation (d := d) (ι := Option Φ) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim true fun _ => false) d
    (fun i => i.elim (convexHull ℝ (S : Set (Pt778 d))) fun T => m778_ri T.1)
    (by
      rintro (_ | T)
      · exact m778_hull_good S
      · exact m778_ri_good T.1)
    (fun i j x _ y _ k hk => absurd k.isLt (by omega))
    (by
      intro x
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      by_cases hx : x ∈ convexHull ℝ (S : Set (Pt778 d))
      · obtain ⟨T, hTS, hT, hxT⟩ := m778_exists_face hx
        rw [Finset.sum_eq_single (⟨T, (hmem T).2 ⟨hTS, hT⟩⟩ : Φ)]
        · simp [hx, hxT]
        · rintro ⟨U, hU⟩ - hne
          obtain ⟨hUS, hU⟩ := (hmem U).1 hU
          refine ite_eq_right fun hxU => hne (Subtype.ext ?_)
          exact (m778_face_subset_of_mem hT hTS hUS hxT hxU).antisymm
            (m778_face_subset_of_mem hU hUS hTS hxU hxT)
        · simp
      · refine (congrArg₂ (· + ·) (ite_eq_right hx) (Finset.sum_eq_zero fun T _ =>
          ite_eq_right fun hxT => hx ?_)).trans (add_zero (0 : ℤ))
        exact convexHull_mono (by exact_mod_cast ((hmem T.1).1 T.2).1) (m778_ri_subset _ hxT))
  rw [Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  rw [m778_chi_true (by simpa using hS)] at h
  have h1 : ∀ T : Φ, m778_chi false (m778_ri T.1) = (-1) ^ dim778 T.1 := by
    intro T
    rw [m778_chi_false (m778_ri_nonempty ((hmem T.1).1 T.2).2.1), m778_span_ri]
    rfl
  simp only [h1] at h
  rw [← Finset.sum_coe_sort Φ]
  rw [← Finset.mul_sum] at h
  linarith

theorem m778_mem_faces {d : ℕ} {S T : Finset (Pt778 d)} {k : ℕ} :
    T ∈ faces778 S k ↔ T ⊆ S ∧ supporting778 S T ∧ dim778 T = k := by
  classical
  unfold faces778
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- A face of a face is a face. -/
theorem m778_face_trans {d : ℕ} {S T U : Finset (Pt778 d)} (hUT : U ⊆ T)
    (h1 : supporting778 S T) (h2 : supporting778 T U) : supporting778 S U := by
  classical
  obtain ⟨-, L, a, hL, hLT⟩ := h1
  obtain ⟨hU, M, b, hM, hMU⟩ := h2
  refine ⟨hU, ?_⟩
  -- a common positive step for the finitely many points outside `T`
  have hstep : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, x ∉ T → e * (M x - b) < a - L x := by
    have key : ∀ R : Finset (Pt778 d), (∀ x ∈ R, 0 < a - L x) →
        ∃ e : ℝ, 0 < e ∧ ∀ x ∈ R, e * (M x - b) < a - L x := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert y R _ ih =>
        intro hR
        obtain ⟨e, he, hR'⟩ := ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
        have hy := hR y (Finset.mem_insert_self _ _)
        refine ⟨min e ((a - L y) / (2 * (|M y - b| + 1))), lt_min he (by positivity), ?_⟩
        intro x hx
        have hm1 := min_le_left e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm2 := min_le_right e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm0 : 0 < min e ((a - L y) / (2 * (|M y - b| + 1))) := lt_min he (by positivity)
        set m := min e ((a - L y) / (2 * (|M y - b| + 1)))
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have h1 : m * (M x - b) ≤ m * (|M x - b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M x - b)]) hm0.le
          have h2 : m * (|M x - b| + 1) ≤ (a - L x) / 2 := by
            have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ |M x - b| + 1)
            refine this.trans (le_of_eq ?_)
            field_simp
          linarith
        · have h1 := hR' x hx
          have h3 := hR x (Finset.mem_insert_of_mem hx)
          rcases le_or_gt (M x - b) 0 with h | h
          · nlinarith
          · nlinarith
    obtain ⟨e, he, h⟩ := key (S.filter fun x => x ∉ T) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hL x hx.1
      have h2 : L x ≠ a := fun h => hx.2 ((hLT x hx.1).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith)
    exact ⟨e, he, fun x hx hxT => h x (Finset.mem_filter.2 ⟨hx, hxT⟩)⟩
  obtain ⟨e, he, hstep⟩ := hstep
  refine ⟨L + e • M, a + e * b, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · have := hM x hxT
      have := (hLT x hx).1 hxT
      nlinarith
    · have := hstep x hx hxT
      nlinarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · rw [hMU x hxT, (hLT x hx).1 hxT]
      constructor
      · intro h; rw [h]
      · intro h
        have : e * (M x - b) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h he.ne'
        · linarith
    · have := hstep x hx hxT
      constructor
      · intro h; exact absurd (hUT h) hxT
      · intro h; nlinarith

theorem m778_dim_mono {d : ℕ} {S T : Finset (Pt778 d)} (h : S ⊆ T) : dim778 S ≤ dim778 T := by
  unfold dim778
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.2 h))

theorem m778_dim_empty {d : ℕ} : dim778 (∅ : Finset (Pt778 d)) = 0 := by
  unfold dim778
  rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]

theorem m778_span_eq_of_dim_le {d : ℕ} {T S : Finset (Pt778 d)} (hTS : T ⊆ S)
    (hd : dim778 S ≤ dim778 T) :
    vectorSpan ℝ (T : Set (Pt778 d)) = vectorSpan ℝ (S : Set (Pt778 d)) :=
  Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ (Finset.coe_subset.2 hTS)) hd

/-- A functional with one value on a set vanishes on its directions. -/
theorem m778_vanish {d : ℕ} {T : Finset (Pt778 d)} {L : Pt778 d →ₗ[ℝ] ℝ} {a : ℝ}
    (h : ∀ x ∈ T, L x = a) : ∀ v ∈ vectorSpan ℝ (T : Set (Pt778 d)), L v = 0 := by
  have h1 : vectorSpan ℝ (T : Set (Pt778 d)) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub, h x hx, h y hy, sub_self]
  exact fun v hv => h1 hv

/-- The only face of full dimension is the whole set. -/
theorem m778_face_full {d : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T)
    (hd : dim778 S ≤ dim778 T) : T = S := by
  obtain ⟨⟨t, ht⟩, L, a, -, hLT⟩ := hT
  have h1 := m778_vanish fun x hx => (hLT x (hTS hx)).1 hx
  rw [m778_span_eq_of_dim_le hTS hd] at h1
  refine hTS.antisymm fun s hs => (hLT s hs).2 ?_
  have h2 := h1 _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs) (Finset.mem_coe.2 (hTS ht)))
  rw [vsub_eq_sub, map_sub, (hLT t (hTS ht)).1 ht] at h2
  linarith

theorem m778_self_face {d : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) : supporting778 S S :=
  ⟨hS, 0, 0, by simp, by simp⟩

theorem m778_f_top {d m : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) (hd : dim778 S = m) :
    m778_f S m = 1 := by
  have : faces778 S m = {S} := by
    ext T
    rw [m778_mem_faces, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact m778_face_full h1 h2 (by omega)
    · rintro rfl
      exact ⟨subset_rfl, m778_self_face hS, hd⟩
  rw [m778_f, this, Finset.card_singleton]

/-- Euler's relation in terms of the face numbers. -/
theorem m778_euler_f {d m : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) (hd : dim778 S = m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * m778_f S k = 1 := by
  classical
  refine Eq.trans ?_ (m778_euler hS)
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (m + 1)) (g := dim778)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ T ∈ (S.powerset.filter fun T => supporting778 S T).filter
        (fun T => dim778 T = k), (-1 : ℤ) ^ dim778 T = (-1) ^ k := fun T hT => by
      rw [(Finset.mem_filter.1 hT).2]
    have h2 : faces778 S k = (S.powerset.filter fun T => supporting778 S T).filter
        (fun T => dim778 T = k) := by
      ext T
      simp only [m778_mem_faces, Finset.mem_filter, Finset.mem_powerset, and_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm, m778_f, h2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have := m778_dim_mono hT.1
    rw [Finset.mem_range]
    omega

theorem m778_nonempty_of_dim {d m : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = m + 1) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [m778_dim_empty] at hd
  omega

theorem m778_euler1 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 1) : m778_f S 0 = 2 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

theorem m778_euler2 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 2) : m778_f S 0 = m778_f S 1 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

theorem m778_euler3 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 3) :
    m778_f S 0 + m778_f S 2 = m778_f S 1 + 2 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

/-- The faces of a face are the faces inside it. -/
theorem m778_faces_below {d k : ℕ} {S T U : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T) :
    U ∈ faces778 T k ↔ U ∈ faces778 S k ∧ U ⊆ T := by
  rw [m778_mem_faces, m778_mem_faces]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans hTS, m778_face_trans h1 hT h2, h3⟩, h1⟩
  · rintro ⟨⟨h1, ⟨h2, L, a, h4, h5⟩, h3⟩, h6⟩
    exact ⟨h6, ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩, h3⟩

open Classical in
theorem m778_card_below {d k : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T) :
    ((faces778 S k).filter fun U => U ⊆ T).card = m778_f T k := by
  rw [m778_f]
  congr 1
  ext U
  rw [Finset.mem_filter, m778_faces_below hTS hT]

/-- All functionals that vanish on an edge direction are combinations of two. -/
theorem m778_two_functionals {G : Finset (Pt778 3)} (hG : dim778 G = 1) {L : Pt778 3 →ₗ[ℝ] ℝ}
    (hL0 : L ≠ 0) (hL : ∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), L v = 0) :
    ∃ M : Pt778 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), M v = 0) ∧
      (∀ p q : ℝ, p • L + q • M = 0 → p = 0 ∧ q = 0) ∧
      ∀ N : Pt778 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), N v = 0) →
        ∃ p q : ℝ, N = p • L + q • M := by
  set V := vectorSpan ℝ (G : Set (Pt778 3)) with hV
  set W : Submodule ℝ (Module.Dual ℝ (Pt778 3)) := V.dualAnnihilator with hW
  have hmem : ∀ N : Pt778 3 →ₗ[ℝ] ℝ, N ∈ W ↔ ∀ v ∈ V, N v = 0 := fun N =>
    Submodule.mem_dualAnnihilator N
  have h1 : Module.finrank ℝ V + Module.finrank ℝ W = 3 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_fin_fun ℝ)
  have h2 : Module.finrank ℝ V = 1 := hG
  have h4 : Module.finrank ℝ W = 2 := by omega
  have hLW : L ∈ W := (hmem L).2 hL
  have hne : (⟨L, hLW⟩ : W) ≠ 0 := fun h => hL0 (congrArg Subtype.val h)
  have h5 : 1 < Module.finrank ℝ W := by omega
  obtain ⟨M, hM⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := W) h5 hne
  refine ⟨M.1, (hmem _).1 M.2, ?_, ?_⟩
  · intro p q h
    exact LinearIndependent.pair_iff.1 hM p q (Subtype.ext h)
  · intro N hN
    have h5 := hM.span_eq_top_of_card_eq_finrank (by simp [h4])
    have h6 : (⟨N, (hmem N).2 hN⟩ : W) ∈ Submodule.span ℝ (Set.range ![⟨L, hLW⟩, M]) := by
      rw [h5]
      trivial
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h6
    obtain ⟨p, q, h7⟩ := h6
    exact ⟨p, q, (congrArg Subtype.val h7).symm⟩

open Classical in
/-- An edge of a three-dimensional polytope is on exactly two facets. -/
theorem m778_two_facets {S G : Finset (Pt778 3)} (hS : dim778 S = 3) (hG : G ∈ faces778 S 1) :
    ((faces778 S 2).filter fun F => G ⊆ F).card = 2 := by
  obtain ⟨hGS, ⟨⟨g, hg⟩, L, a, hL, hLG⟩, hGd⟩ := m778_mem_faces.1 hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  -- a functional with one value on `S` is zero
  have htop : vectorSpan ℝ (S : Set (Pt778 3)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hS)
  have hzero : ∀ N : Pt778 3 →ₗ[ℝ] ℝ, (∀ s ∈ S, N s = N g) → N = 0 := by
    intro N hN
    have h1 := m778_vanish hN
    rw [htop] at h1
    exact LinearMap.ext fun v => h1 v trivial
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h1 : G = S := by
      refine hGS.antisymm fun s hs => (hLG s hs).2 ?_
      rw [← hLg]
      rfl
    rw [h1] at hGd
    omega
  obtain ⟨M, hM, hind, hall⟩ := m778_two_functionals hGd hL0
    (m778_vanish fun x hx => (hLG x (hGS hx)).1 hx)
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 := hM _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [vsub_eq_sub, map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt778 3 → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m778_dim_mono h
    omega
  obtain ⟨u, hu, humax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hu hl
  -- the face given by a supporting slope
  set F : ℝ → Finset (Pt778 3) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  -- not all slopes agree
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : M + c • L = 0 := by
      refine hzero _ fun s hs => ?_
      rw [← h] at hs
      obtain ⟨hs, h2 | h2⟩ := (hmemF c s).1 hs
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s h2, (hLG s hs).1 h2, hLg]
      · by_cases hsG : s ∈ G
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s hsG, (hLG s hs).1 hsG, hLg]
        · have h3 := hrs s hs hsG
          rw [h2] at h3
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
          linarith
    have h2 := hind c 1 (by rw [one_smul, add_comm]; exact h1)
    exact one_ne_zero h2.2
  have hsupp : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) → F c ∈ faces778 S 2 := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    have hsup : supporting778 S (F c) := by
      refine ⟨⟨g, hGF c hg⟩, ?_⟩
      rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    refine m778_mem_faces.2 ⟨hFS c, hsup, ?_⟩
    have h1 : dim778 (F c) < 3 := by
      by_contra h
      exact hFne c (m778_face_full (hFS c) hsup (by omega))
    have h2 : 1 < dim778 (F c) := by
      by_contra h
      have h3 := m778_span_eq_of_dim_le (hGF c) (by omega)
      have h4 := m778_vanish fun x hx => (hLG x (hGS hx)).1 hx
      rw [h3] at h4
      have h5 := h4 _ (vsub_mem_vectorSpan ℝ
        (Finset.mem_coe.2 ((hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩)) (Finset.mem_coe.2 (hGF c hg)))
      rw [vsub_eq_sub, map_sub, hLg] at h5
      exact hs₀G ((hLG s₀ hs₀).2 (by linarith))
    omega
  have hu' : ∀ s ∈ S, s ∉ G → r s ≤ r u := fun s hs hsG =>
    humax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hFu := hsupp (r u) ⟨u, hu.1, hu.2, rfl⟩ (Or.inl hu')
  have hFl := hsupp (r l) ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl')
  have hul : r u ≠ r l := by
    intro h
    refine hFne (r u) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
    by_cases hsG : s ∈ G
    · exact Or.inl hsG
    · exact Or.inr (le_antisymm (hu' s hs hsG) (h ▸ hl' s hs hsG))
  have hFul : F (r u) ≠ F (r l) := by
    intro h
    have h1 : u ∈ F (r u) := (hmemF _ u).2 ⟨hu.1, Or.inr rfl⟩
    rw [h] at h1
    rcases ((hmemF _ u).1 h1).2 with h2 | h2
    · exact hu.2 h2
    · exact hul h2
  have hkey : (faces778 S 2).filter (fun F => G ⊆ F) = {F (r u), F (r l)} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hGT⟩
      obtain ⟨hTS, ⟨-, N, b, hN, hNT⟩, hTd⟩ := m778_mem_faces.1 hT
      have hNG : ∀ x ∈ G, N x = b := fun x hx => (hNT x (hGS hx)).1 (hGT hx)
      obtain ⟨p, q, hpq⟩ := hall N (m778_vanish hNG)
      have hNs : ∀ s ∈ S, s ∉ G → N s - b = (q * r s - p) * (a - L s) := by
        intro s hs hsG
        have h1 := hrs s hs hsG
        rw [← hNG g hg, hpq]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
        linear_combination q * h1
      have hle : ∀ s ∈ S, s ∉ G → q * r s ≤ p := by
        intro s hs hsG
        have h1 := hNs s hs hsG
        have h2 := hN s hs
        have h3 := hpos s hs hsG
        by_contra h
        push Not at h
        have := mul_pos (sub_pos.2 h) h3
        linarith
      have hiff : ∀ s ∈ S, s ∉ G → (s ∈ T ↔ q * r s = p) := by
        intro s hs hsG
        rw [hNT s hs]
        have h1 := hNs s hs hsG
        have h3 := hpos s hs hsG
        constructor
        · intro h
          rw [h, sub_self] at h1
          rcases mul_eq_zero.1 h1.symm with h4 | h4 <;> linarith
        · intro h
          rw [h, sub_self, zero_mul] at h1
          linarith
      -- `T` has a point outside `G`
      obtain ⟨s₀, hs₀T, hs₀G⟩ : ∃ s ∈ T, s ∉ G := by
        by_contra h
        push Not at h
        have := m778_dim_mono (show T ⊆ G from h)
        omega
      have hs₀S := hTS hs₀T
      have hs₀ := (hiff s₀ hs₀S hs₀G).1 hs₀T
      have hTF : q ≠ 0 → T = F (r s₀) := by
        intro hq
        ext s
        rw [hmemF]
        by_cases hsG : s ∈ G
        · simp [hsG, hGT hsG, hGS hsG]
        · constructor
          · intro hs
            refine ⟨hTS hs, Or.inr (mul_left_cancel₀ hq ?_)⟩
            rw [(hiff s (hTS hs) hsG).1 hs, hs₀]
          · rintro ⟨hs, h⟩
            refine (hiff s hs hsG).2 ?_
            rw [h.resolve_left hsG, hs₀]
      rcases lt_trichotomy q 0 with hq | hq | hq
      · right
        rw [hTF hq.ne]
        congr 1
        refine le_antisymm ?_ (hl' s₀ hs₀S hs₀G)
        have h1 := hle l hl.1 hl.2
        by_contra h
        push Not at h
        nlinarith
      · exfalso
        have hp : p = 0 := by rw [← hs₀, hq, zero_mul]
        have h1 : T = S := by
          refine hTS.antisymm fun s hs => ?_
          by_cases hsG : s ∈ G
          · exact hGT hsG
          · exact (hiff s hs hsG).2 (by rw [hq, hp, zero_mul])
        rw [h1] at hTd
        omega
      · left
        rw [hTF hq.ne']
        congr 1
        refine le_antisymm (hu' s₀ hs₀S hs₀G) ?_
        have h1 := hle u hu.1 hu.2
        by_contra h
        push Not at h
        nlinarith
    · rintro (rfl | rfl)
      · exact ⟨hFu, hGF _⟩
      · exact ⟨hFl, hGF _⟩
  rw [hkey, Finset.card_pair hFul]

/-! Faces of neighbouring dimensions -/

theorem m778_face_restrict {d : ℕ} {S T U : Finset (Pt778 d)} (hTS : T ⊆ S) (_hUT : U ⊆ T)
    (hU : supporting778 S U) : supporting778 T U := by
  obtain ⟨h2, L, a, h4, h5⟩ := hU
  exact ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩

theorem m778_dim_lt {d : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T)
    (hne : T ≠ S) : dim778 T < dim778 S := by
  by_contra h
  exact hne (m778_face_full hTS hT (by omega))

theorem m778_dim_single {d : ℕ} (x : Pt778 d) : dim778 ({x} : Finset (Pt778 d)) = 0 := by
  unfold dim778
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

theorem m778_eq_single {d : ℕ} {T : Finset (Pt778 d)} (hd : dim778 T = 0) {v : Pt778 d} (hv : v ∈ T) :
    T = {v} := by
  have h1 : vectorSpan ℝ (T : Set (Pt778 d)) = ⊥ := Submodule.finrank_eq_zero.1 hd
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have h2 := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hv)
    rw [h1, Submodule.mem_bot, vsub_eq_sub] at h2
    exact sub_eq_zero.1 h2
  · rintro rfl
    exact hv

/-- Every nonempty finite set has a vertex. -/
theorem m778_exists_vertex {d : ℕ} : ∀ (n : ℕ) (S : Finset (Pt778 d)), S.card = n → S.Nonempty →
    ∃ v ∈ S, supporting778 S {v} := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    by_cases h : ∀ x ∈ S, ∀ y ∈ S, x = y
    · obtain ⟨v, hv⟩ := hS
      have : S = {v} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => h x hx v hv, fun hx => hx ▸ hv⟩
      refine ⟨v, hv, ?_⟩
      rw [this]
      exact m778_self_face (Finset.singleton_nonempty v)
    · push Not at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun z => z i) hS
      set T := S.filter fun z => z i = m i with hT
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hmT : m ∈ T := Finset.mem_filter.2 ⟨hm, rfl⟩
      have hTf : supporting778 S T := by
        refine ⟨⟨m, hmT⟩, LinearMap.proj i, m i, fun z hz => hmax z hz, fun z hz => ?_⟩
        simp only [hT, Finset.mem_filter, hz, true_and, LinearMap.proj_apply]
      have hlt : T.card < S.card := by
        refine Finset.card_lt_card ⟨hTS, fun h => hi ?_⟩
        rw [(Finset.mem_filter.1 (h hx)).2, (Finset.mem_filter.1 (h hy)).2]
      obtain ⟨v, hv, hvT⟩ := ih T.card (by omega) T rfl ⟨m, hmT⟩
      exact ⟨v, hTS hv, m778_face_trans (Finset.singleton_subset_iff.2 hv) hTf hvT⟩

theorem m778_exists_small {ι : Type*} (P : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ P, 0 < f i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ P, e * g i ≤ f i := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j P _ ih =>
    obtain ⟨e, he, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj := h j (Finset.mem_insert_self _ _)
    have hp : 0 < f j / (|g j| + 1) := by positivity
    refine ⟨min e (f j / (|g j| + 1)), lt_min he hp, fun i hi => ?_⟩
    have hm : 0 < min e (f j / (|g j| + 1)) := lt_min he hp
    rcases Finset.mem_insert.1 hi with rfl | hi
    · calc min e (f i / (|g i| + 1)) * g i ≤ min e (f i / (|g i| + 1)) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g i)]) hm.le
        _ ≤ f i / (|g i| + 1) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = f i := by field_simp
    · rcases le_or_gt (g i) 0 with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos hm.le h2).trans
          (h i (Finset.mem_insert_of_mem hi)).le
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le).trans (h1 i hi)

/-- Two steps below the top there are two different faces above a given face. -/
theorem m778_two_between {d : ℕ} {S G : Finset (Pt778 d)} (hGS : G ⊆ S) (hG : supporting778 S G)
    (hd : dim778 G + 2 ≤ dim778 S) :
    ∃ A B : Finset (Pt778 d), (A ⊆ S ∧ supporting778 S A ∧ G ⊆ A ∧ A ≠ G ∧ A ≠ S) ∧
      (B ⊆ S ∧ supporting778 S B ∧ G ⊆ B ∧ B ≠ G ∧ B ≠ S) ∧ A ≠ B := by
  classical
  obtain ⟨⟨g, hg⟩, L, a, hL, hLG⟩ := hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  set V := vectorSpan ℝ (G : Set (Pt778 d)) with hV
  set U := vectorSpan ℝ (S : Set (Pt778 d)) with hU
  -- a direction of `S` on which `L` is zero and that is not a direction of `G`
  obtain ⟨u, huU, huL, huV⟩ : ∃ u ∈ U, L u = 0 ∧ u ∉ V := by
    by_contra h
    push Not at h
    have h1 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) +
        Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) = Module.finrank ℝ U :=
      LinearMap.finrank_range_add_finrank_ker (L.domRestrict U)
    have h2 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    have h3 : (LinearMap.ker (L.domRestrict U)).map U.subtype ≤ V := by
      rintro _ ⟨⟨x, hxU⟩, hx, rfl⟩
      exact h x hxU hx
    have h4 : Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) ≤ Module.finrank ℝ V := by
      rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker (L.domRestrict U))]
      exact Submodule.finrank_mono h3
    have h5 : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ U := hd
    omega
  obtain ⟨M, hMu, hMV⟩ := Submodule.exists_le_ker_of_notMem huV
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 : M (x - g) = 0 :=
      hMV (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt778 d → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m778_dim_mono h
    omega
  obtain ⟨p, hp, hpmax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hp hl
  set F : ℝ → Finset (Pt778 d) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : ∀ s ∈ S, (M + c • L) s = M g + c * a := by
      intro s hs
      rw [← h] at hs
      obtain ⟨hs, h2⟩ := (hmemF c s).1 hs
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hsG : s ∈ G
      · rw [hMG s hsG, (hLG s hs).1 hsG]
      · have h3 := hrs s hs hsG
        rw [h2.resolve_left hsG] at h3
        linarith
    have h2 := m778_vanish h1 u huU
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huL, mul_zero,
      add_zero] at h2
    exact hMu h2
  have hkey : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) →
      F c ⊆ S ∧ supporting778 S (F c) ∧ G ⊆ F c ∧ F c ≠ G ∧ F c ≠ S := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    refine ⟨hFS c, ⟨⟨g, hGF c hg⟩, ?_⟩, hGF c, fun h => hs₀G ?_, hFne c⟩
    · rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    · rw [← h]
      exact (hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩
  have hp' : ∀ s ∈ S, s ∉ G → r s ≤ r p := fun s hs hsG =>
    hpmax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  refine ⟨F (r p), F (r l), hkey _ ⟨p, hp.1, hp.2, rfl⟩ (Or.inl hp'),
    hkey _ ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl'), fun h => ?_⟩
  have h1 : p ∈ F (r p) := (hmemF _ p).2 ⟨hp.1, Or.inr rfl⟩
  rw [h] at h1
  have h2 := ((hmemF _ p).1 h1).2.resolve_left hp.2
  refine hFne (r p) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
  by_cases hsG : s ∈ G
  · exact Or.inl hsG
  · exact Or.inr (le_antisymm (hp' s hs hsG) (h2 ▸ hl' s hs hsG))

/-- Two different faces of the same dimension meet in a face of smaller dimension. -/
theorem m778_inter_face {d k : ℕ} {S A B : Finset (Pt778 d)} [DecidableEq (Pt778 d)]
    (hA : A ∈ faces778 S k) (hB : B ∈ faces778 S k) (hne : A ≠ B) (hAB : (A ∩ B).Nonempty) :
    A ∩ B ⊆ S ∧ supporting778 S (A ∩ B) ∧ dim778 (A ∩ B) < k := by
  obtain ⟨hAS, ⟨hA1, L, a, hL, hLA⟩, hAd⟩ := m778_mem_faces.1 hA
  obtain ⟨hBS, ⟨hB1, M, b, hM, hMB⟩, hBd⟩ := m778_mem_faces.1 hB
  have hsub : A ∩ B ⊆ S := Finset.inter_subset_left.trans hAS
  have hsup : supporting778 S (A ∩ B) := by
    refine ⟨hAB, L + M, a + b, fun x hx => add_le_add (hL x hx) (hM x hx), fun x hx => ?_⟩
    rw [Finset.mem_inter, hLA x hx, hMB x hx, LinearMap.add_apply]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      have h1 := hL x hx
      have h2 := hM x hx
      constructor <;> linarith
  refine ⟨hsub, hsup, ?_⟩
  by_contra h
  have h1 : A ∩ B = A := m778_face_full Finset.inter_subset_left
    (m778_face_restrict hAS Finset.inter_subset_left hsup) (by omega)
  have h2 : A ⊆ B := fun x hx => (Finset.mem_inter.1 (h1.symm ▸ hx)).2
  exact hne (m778_face_full h2 (m778_face_restrict hBS h2 ⟨hA1, L, a, hL, hLA⟩) (by omega))

/-- A vertex of a polygon is on two edges. -/
theorem m778_polygon_edges {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 2) {v : Pt778 d} (hv : v ∈ S)
    (hvS : supporting778 S {v}) :
    ∃ A ∈ faces778 S 1, ∃ B ∈ faces778 S 1, v ∈ A ∧ v ∈ B ∧ A ≠ B := by
  obtain ⟨A, B, ⟨hA1, hA2, hA3, hA4, hA5⟩, ⟨hB1, hB2, hB3, hB4, hB5⟩, hAB⟩ :=
    m778_two_between (Finset.singleton_subset_iff.2 hv) hvS (by rw [m778_dim_single]; omega)
  have h1 := m778_dim_lt hA3 (m778_face_restrict hA1 hA3 hvS) hA4.symm
  have h2 := m778_dim_lt hB3 (m778_face_restrict hB1 hB3 hvS) hB4.symm
  have h3 := m778_dim_lt hA1 hA2 hA5
  have h4 := m778_dim_lt hB1 hB2 hB5
  rw [m778_dim_single] at h1 h2
  exact ⟨A, m778_mem_faces.2 ⟨hA1, hA2, by omega⟩, B, m778_mem_faces.2 ⟨hB1, hB2, by omega⟩,
    Finset.singleton_subset_iff.1 hA3, Finset.singleton_subset_iff.1 hB3, hAB⟩

/-- A one-dimensional face has a second vertex. -/
theorem m778_other_vertex {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 1) (v : Pt778 d) :
    ∃ w ∈ S, supporting778 S {w} ∧ w ≠ v := by
  classical
  have h1 : 1 < (faces778 S 0).card := by
    have := m778_euler1 hS
    unfold m778_f at this
    omega
  obtain ⟨W, hW, hWv⟩ := Finset.exists_mem_ne h1 {v}
  obtain ⟨hWS, hWs, hWd⟩ := m778_mem_faces.1 hW
  obtain ⟨w, hw⟩ := hWs.1
  have h2 := m778_eq_single hWd hw
  refine ⟨w, hWS hw, h2 ▸ hWs, fun h => hWv ?_⟩
  rw [h2, h]

/-- A polygon has at least three vertices. -/
theorem m778_polygon_three {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 2) : 3 ≤ m778_f S 0 := by
  classical
  obtain ⟨v, hv, hvS⟩ := m778_exists_vertex _ S rfl (m778_nonempty_of_dim hS)
  obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m778_polygon_edges hS hv hvS
  obtain ⟨hAS, hAs, hAd⟩ := m778_mem_faces.1 hA
  obtain ⟨hBS, hBs, hBd⟩ := m778_mem_faces.1 hB
  obtain ⟨x, hx, hxA, hxv⟩ := m778_other_vertex hAd v
  obtain ⟨y, hy, hyB, hyv⟩ := m778_other_vertex hBd v
  have hxy : x ≠ y := by
    rintro rfl
    have hvm : v ∈ A ∩ B := Finset.mem_inter.2 ⟨hvA, hvB⟩
    obtain ⟨-, -, h1⟩ := m778_inter_face hA hB hAB ⟨v, hvm⟩
    have h2 := m778_eq_single (by omega) hvm
    have h3 : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hx, hy⟩
    rw [h2, Finset.mem_singleton] at h3
    exact hxv h3
  have hmem : ∀ {z : Pt778 d}, z ∈ S → supporting778 S {z} → {z} ∈ faces778 S 0 := fun hz h =>
    m778_mem_faces.2 ⟨Finset.singleton_subset_iff.2 hz, h, m778_dim_single _⟩
  have h1 := hmem hv hvS
  have h2 := hmem (hAS hx) (m778_face_trans (Finset.singleton_subset_iff.2 hx) hAs hxA)
  have h3 := hmem (hBS hy) (m778_face_trans (Finset.singleton_subset_iff.2 hy) hBs hyB)
  have h4 : ({{v}, {x}, {y}} : Finset (Finset (Pt778 d))) ⊆ faces778 S 0 := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> assumption
  have h5 : ({{v}, {x}, {y}} : Finset (Finset (Pt778 d))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simpa using hxv.symm, by simpa using hyv.symm, by simpa using hxy, rfl⟩
  rw [m778_f, ← h5]
  exact Finset.card_le_card h4

/-- A proper face is in a facet. -/
theorem m778_in_facet {d : ℕ} {S T : Finset (Pt778 d)} (hS : dim778 S = 3) (hTS : T ⊆ S)
    (hT : supporting778 S T) (hne : T ≠ S) : ∃ F ∈ faces778 S 2, T ⊆ F := by
  have step : ∀ U : Finset (Pt778 d), U ⊆ S → supporting778 S U → dim778 U ≤ 1 →
      ∃ A, A ⊆ S ∧ supporting778 S A ∧ U ⊆ A ∧ dim778 U < dim778 A ∧ dim778 A < 3 := by
    intro U hUS hU hd
    obtain ⟨A, -, ⟨hA1, hA2, hA3, hA4, hA5⟩, -, -⟩ := m778_two_between hUS hU (by omega)
    exact ⟨A, hA1, hA2, hA3, m778_dim_lt hA3 (m778_face_restrict hA1 hA3 hU) hA4.symm,
      hS ▸ m778_dim_lt hA1 hA2 hA5⟩
  have h1 := m778_dim_lt hTS hT hne
  by_cases h2 : dim778 T = 2
  · exact ⟨T, m778_mem_faces.2 ⟨hTS, hT, h2⟩, subset_rfl⟩
  · obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := step T hTS hT (by omega)
    by_cases h3 : dim778 A = 2
    · exact ⟨A, m778_mem_faces.2 ⟨hA1, hA2, h3⟩, hA3⟩
    · obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := step A hA1 hA2 (by omega)
      exact ⟨B, m778_mem_faces.2 ⟨hB1, hB2, by omega⟩, hA3.trans hB3⟩

open Classical in
/-- A vertex of a three-dimensional polytope is on at least three edges. -/
theorem m778_three_edges {S : Finset (Pt778 3)} (hS : dim778 S = 3) {v : Pt778 3} (hv : v ∈ S)
    (hvS : supporting778 S {v}) : 3 ≤ ((faces778 S 1).filter fun G => v ∈ G).card := by
  have hlift : ∀ {F G : Finset (Pt778 3)}, F ∈ faces778 S 2 → G ∈ faces778 F 1 →
      G ∈ faces778 S 1 ∧ G ⊆ F := by
    intro F G hF hG
    obtain ⟨hFS, hFs, -⟩ := m778_mem_faces.1 hF
    exact (m778_faces_below hFS hFs).1 hG
  have hin : ∀ {F : Finset (Pt778 3)}, F ∈ faces778 S 2 → v ∈ F → ∀ G : Finset (Pt778 3),
      ∃ A ∈ faces778 S 1, A ⊆ F ∧ v ∈ A ∧ A ≠ G := by
    intro F hF hvF G
    obtain ⟨hFS, hFs, hFd⟩ := m778_mem_faces.1 hF
    obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m778_polygon_edges hFd hvF
      (m778_face_restrict hFS (Finset.singleton_subset_iff.2 hvF) hvS)
    by_cases h : A = G
    · exact ⟨B, (hlift hF hB).1, (hlift hF hB).2, hvB, fun h' => hAB (h.trans h'.symm)⟩
    · exact ⟨A, (hlift hF hA).1, (hlift hF hA).2, hvA, h⟩
  obtain ⟨F₀, hF₀, hvF₀⟩ := m778_in_facet hS (Finset.singleton_subset_iff.2 hv) hvS (by
    intro h
    rw [← h, m778_dim_single] at hS
    omega)
  obtain ⟨G, hG, hGF₀, hvG, -⟩ := hin hF₀ (Finset.singleton_subset_iff.1 hvF₀) ∅
  have h2 := m778_two_facets hS hG
  obtain ⟨A, B, hAB, hfil⟩ := Finset.card_eq_two.1 h2
  have hA : A ∈ (faces778 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  have hB : B ∈ (faces778 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  rw [Finset.mem_filter] at hA hB
  obtain ⟨P, hP, hPA, hvP, hPG⟩ := hin hA.1 (hA.2 hvG) G
  obtain ⟨Q, hQ, hQB, hvQ, hQG⟩ := hin hB.1 (hB.2 hvG) G
  have hPQ : P ≠ Q := by
    rintro rfl
    obtain ⟨h3, h4, h5⟩ := m778_inter_face hA.1 hB.1 hAB ⟨v, Finset.mem_inter.2 ⟨hA.2 hvG, hB.2 hvG⟩⟩
    have h6 : ∀ R ∈ faces778 S 1, R ⊆ A → R ⊆ B → R = A ∩ B := by
      intro R hR hRA hRB
      obtain ⟨hR1, hR2, hR3⟩ := m778_mem_faces.1 hR
      have h7 := Finset.subset_inter hRA hRB
      exact m778_face_full h7 (m778_face_restrict h3 h7 hR2) (by omega)
    exact hPG ((h6 P hP hPA hQB).trans (h6 G hG hA.2 hB.2).symm)
  have h3 : ({G, P, Q} : Finset (Finset (Pt778 3))) ⊆ (faces778 S 1).filter fun G => v ∈ G := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_filter]
    rcases hT with rfl | rfl | rfl
    · exact ⟨hG, hvG⟩
    · exact ⟨hP, hvP⟩
    · exact ⟨hQ, hvQ⟩
  have h4 : ({G, P, Q} : Finset (Finset (Pt778 3))).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hPG.symm, hQG.symm, hPQ, rfl⟩
  exact h4.symm.le.trans (Finset.card_le_card h3)

/-- The number of pairs of an edge and a facet. -/
theorem m778_edge_facet_count {S : Finset (Pt778 3)} (hS : dim778 S = 3) :
    ∑ F ∈ faces778 S 2, m778_f F 0 = 2 * m778_f S 1 := by
  classical
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := faces778 S 2) (t := faces778 S 1) (fun F G : Finset (Pt778 3) => G ⊆ F)
  have h2 : ∀ F ∈ faces778 S 2, (Finset.bipartiteAbove (fun F G : Finset (Pt778 3) => G ⊆ F)
      (faces778 S 1) F).card = m778_f F 0 := by
    intro F hF
    obtain ⟨hFS, hFs, hFd⟩ := m778_mem_faces.1 hF
    rw [m778_euler2 hFd, ← m778_card_below hFS hFs]
    exact congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])
  have h3 : ∀ G ∈ faces778 S 1, (Finset.bipartiteBelow (fun F G : Finset (Pt778 3) => G ⊆ F)
      (faces778 S 2) G).card = 2 := by
    intro G hG
    exact (congrArg Finset.card (by ext F; simp [Finset.bipartiteBelow])).trans (m778_two_facets hS hG)
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h1
  rw [h1, m778_f, mul_comm]

/-- Every three-dimensional polytope has a two-dimensional face with at most five vertices. -/
theorem m778_small_face {S : Finset (Pt778 3)} (hS : dim778 S = 3) :
    ∃ T ∈ faces778 S 2, 3 ≤ m778_f T 0 ∧ m778_f T 0 ≤ 5 := by
  classical
  by_contra hcon
  have h6 : ∀ F ∈ faces778 S 2, 6 ≤ m778_f F 0 := by
    intro F hF
    have h3 := m778_polygon_three (m778_mem_faces.1 hF).2.2
    by_contra h
    exact hcon ⟨F, hF, h3, by omega⟩
  have h1 : m778_f S 2 * 6 ≤ 2 * m778_f S 1 := by
    rw [← m778_edge_facet_count hS, m778_f, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h6
  have h2 : m778_f S 0 * 3 ≤ m778_f S 1 * 2 := by
    refine Finset.card_mul_le_card_mul (s := faces778 S 0) (t := faces778 S 1)
      (fun V G : Finset (Pt778 3) => V ⊆ G) ?_ ?_
    · intro V hV
      obtain ⟨hVS, hVs, hVd⟩ := m778_mem_faces.1 hV
      obtain ⟨v, hv⟩ := hVs.1
      have h3 := m778_eq_single hVd hv
      subst h3
      exact (m778_three_edges hS (hVS hv) hVs).trans
        (le_of_eq (congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])))
    · intro G hG
      obtain ⟨hGS, hGs, hGd⟩ := m778_mem_faces.1 hG
      rw [← m778_euler1 hGd, ← m778_card_below hGS hGs]
      exact le_of_eq (congrArg Finset.card (by ext V; simp [Finset.bipartiteBelow]))
  have h0 := m778_euler3 hS
  omega

/-- The span of the differences of an affine image. -/
theorem m778_span_image {d k : ℕ} (φ : Pt778 d →ₗ[ℝ] Pt778 k) (c : Pt778 d) (A : Set (Pt778 d)) :
    vectorSpan ℝ ((fun x => φ (x - c)) '' A) = (vectorSpan ℝ A).map φ := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨-, ⟨x, hx, rfl⟩, -, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x - y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    simp only [vsub_eq_sub, map_sub]
    abel
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
    simp only [vsub_eq_sub, map_sub]
    abel

/-- A rank computation for an injective image. -/
theorem m778_rank_map {d k : ℕ} (φ : Pt778 d →ₗ[ℝ] Pt778 k) (V : Submodule ℝ (Pt778 d))
    (h : ∀ v ∈ V, φ v = 0 → v = 0) :
    Module.finrank ℝ (V.map φ) = Module.finrank ℝ V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict V)
  have h2 : LinearMap.ker (φ.domRestrict V) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hz
    exact Subtype.ext (h v hv (LinearMap.mem_ker.1 hz))
  rw [LinearMap.range_domRestrict, h2] at h1
  simpa using h1

/-- A polytope of dimension `k` can be moved into the space of dimension `k`,
keeping its faces and all their dimensions. -/
theorem m778_transport {d k : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = k) (hne : S.Nonempty) :
    ∃ f : Pt778 d → Pt778 k, Set.InjOn f (S : Set (Pt778 d)) ∧
      (∀ A ⊆ S, ∀ B ⊆ A, (supporting778 A B ↔ supporting778 (A.image f) (B.image f))) ∧
      (∀ A ⊆ S, dim778 (A.image f) = dim778 A) := by
  classical
  obtain ⟨c, hc⟩ := hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (vectorSpan ℝ (S : Set (Pt778 d)))
  set U := vectorSpan ℝ (S : Set (Pt778 d)) with hUdef
  set p := U.projectionOnto K hK with hpdef
  set e : U ≃ₗ[ℝ] (Pt778 k) := (Module.finBasisOfFinrankEq ℝ U hS).equivFun with hedef
  set φ : Pt778 d →ₗ[ℝ] Pt778 k := e.toLinearMap ∘ₗ p with hφdef
  have hpu : ∀ u : Pt778 d, ∀ hu : u ∈ U, p u = ⟨u, hu⟩ := fun u hu =>
    Submodule.projectionOnto_apply_left hK ⟨u, hu⟩
  have hφu : ∀ u : Pt778 d, ∀ hu : u ∈ U, φ u = e ⟨u, hu⟩ := by
    intro u hu
    simp [hφdef, hpu u hu]
  have hker : ∀ v ∈ U, φ v = 0 → v = 0 := by
    intro v hv h
    rw [hφu v hv] at h
    have : (⟨v, hv⟩ : U) = 0 := e.injective (by simpa using h)
    exact congrArg Subtype.val this
  have hsub : ∀ A ⊆ S, vectorSpan ℝ (A : Set (Pt778 d)) ≤ U :=
    fun A hA => vectorSpan_mono ℝ (by exact_mod_cast hA)
  have hdiff : ∀ x ∈ S, x - c ∈ U := by
    intro x hx
    have := vsub_mem_vectorSpan ℝ (show x ∈ (S : Set (Pt778 d)) from hx)
      (show c ∈ (S : Set (Pt778 d)) from hc)
    simpa using this
  refine ⟨fun x => φ (x - c), ?_, ?_, ?_⟩
  · intro x hx y hy h
    have hb : φ (x - c) = φ (y - c) := h
    have h1 : φ ((x - c) - (y - c)) = 0 := by rw [map_sub, hb, sub_self]
    have h2 : (x - c) - (y - c) ∈ U := Submodule.sub_mem _ (hdiff x hx) (hdiff y hy)
    have := hker _ h2 h1
    have : x - y = 0 := by
      have h3 : (x - c) - (y - c) = x - y := by abel
      rwa [h3] at this
    exact sub_eq_zero.1 this
  · intro A hA B hB
    have hAS : ∀ x ∈ A, x ∈ S := fun x hx => hA hx
    have hinj : ∀ x ∈ A, ∀ y ∈ A, φ (x - c) = φ (y - c) → x = y := by
      intro x hx y hy h
      have h1 : φ ((x - c) - (y - c)) = 0 := by rw [map_sub, h, sub_self]
      have h2 : (x - c) - (y - c) ∈ U :=
        Submodule.sub_mem _ (hdiff x (hAS x hx)) (hdiff y (hAS y hy))
      have h4 := hker _ h2 h1
      have h3 : (x - c) - (y - c) = x - y := by abel
      exact sub_eq_zero.1 (by rwa [h3] at h4)
    have hmemB : ∀ x ∈ A, (φ (x - c) ∈ B.image (fun x => φ (x - c)) ↔ x ∈ B) := by
      intro x hx
      constructor
      · intro h
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 h
        exact hinj y (hB hy) x hx hxy ▸ hy
      · intro h; exact Finset.mem_image_of_mem _ h
    constructor
    · rintro ⟨⟨b, hb⟩, L, a, h1, h2⟩
      refine ⟨⟨_, Finset.mem_image_of_mem _ hb⟩,
        (L.domRestrict U) ∘ₗ e.symm.toLinearMap, a - L c, ?_, ?_⟩
      · rintro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        have h3 : ((L.domRestrict U) ∘ₗ e.symm.toLinearMap) (φ (x - c)) = L x - L c := by
          rw [hφu _ (hdiff x (hAS x hx))]
          simp [LinearMap.domRestrict_apply, map_sub]
        rw [h3]
        have := h1 x hx
        linarith
      · rintro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        have h3 : ((L.domRestrict U) ∘ₗ e.symm.toLinearMap) (φ (x - c)) = L x - L c := by
          rw [hφu _ (hdiff x (hAS x hx))]
          simp [LinearMap.domRestrict_apply, map_sub]
        rw [h3, hmemB x hx, h2 x hx]
        constructor
        · intro h; linarith
        · intro h; linarith
    · rintro ⟨⟨z, hz⟩, M, b, h1, h2⟩
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨⟨b0, hb0⟩, M ∘ₗ φ, b + M (φ c), ?_, ?_⟩
      · intro x hx
        have h3 : M (φ (x - c)) = (M ∘ₗ φ) x - M (φ c) := by
          simp [map_sub]
        have := h1 _ (Finset.mem_image_of_mem (fun x => φ (x - c)) hx)
        rw [h3] at this
        linarith
      · intro x hx
        have h3 : M (φ (x - c)) = (M ∘ₗ φ) x - M (φ c) := by
          simp [map_sub]
        have h4 := h2 _ (Finset.mem_image_of_mem (fun x => φ (x - c)) hx)
        rw [h3, hmemB x hx] at h4
        rw [h4]
        constructor
        · intro h; linarith
        · intro h; linarith
  · intro A hA
    have h1 : ((A.image (fun x => φ (x - c))) : Set (Pt778 k))
        = (fun x => φ (x - c)) '' (A : Set (Pt778 d)) := by
      simp [Finset.coe_image]
    unfold dim778
    rw [h1, m778_span_image]
    exact m778_rank_map φ _ (fun v hv h => hker v (hsub A hA hv) h)

/-- Faces and their counts are the same after the move. -/
theorem m778_f_image {d k : ℕ} {S A : Finset (Pt778 d)} {f : Pt778 d → Pt778 k}
    (hinj : Set.InjOn f (S : Set (Pt778 d)))
    (hsup : ∀ A ⊆ S, ∀ B ⊆ A, (supporting778 A B ↔ supporting778 (A.image f) (B.image f)))
    (hdim : ∀ A ⊆ S, dim778 (A.image f) = dim778 A) (hA : A ⊆ S) (j : ℕ) :
    m778_f (A.image f) j = m778_f A j := by
  classical
  have hone : ∀ B ⊆ S, ∀ C ⊆ S, B.image f = C.image f → B = C := by
    intro B hBS C hCS h
    have key : ∀ X, ∀ hX : X ⊆ S, ∀ Y, Y ⊆ S → X.image f = Y.image f → X ⊆ Y := by
      intro X hXS Y hYS h x hx
      have : f x ∈ Y.image f := h ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      exact hinj (hYS hy) (hXS hx) hxy ▸ hy
    exact Finset.Subset.antisymm (key B hBS C hCS h) (key C hCS B hBS h.symm)
  have hfaces : faces778 (A.image f) j = (faces778 A j).image (Finset.image f) := by
    ext T
    simp only [faces778, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hT, hTs, hTd⟩
      refine ⟨A.filter fun x => f x ∈ T, ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
      · have h5 : (A.filter fun x => f x ∈ T).image f = T := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
          · intro hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT hz)
            exact ⟨x, ⟨hx, hz⟩, rfl⟩
        exact (hsup A hA _ (Finset.filter_subset _ _)).2 (by rwa [h5])
      · have h5 : (A.filter fun x => f x ∈ T).image f = T := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
          · intro hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT hz)
            exact ⟨x, ⟨hx, hz⟩, rfl⟩
        rw [← hdim _ ((Finset.filter_subset _ _).trans hA), h5]
        exact hTd
      · ext z
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT hz)
          exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨B, ⟨hBA, hBs, hBd⟩, rfl⟩
      refine ⟨Finset.image_subset_image hBA, (hsup A hA B hBA).1 hBs, ?_⟩
      rw [hdim _ (hBA.trans hA)]
      exact hBd
  unfold m778_f
  rw [hfaces, Finset.card_image_of_injOn]
  intro B hB C hC h
  simp only [faces778, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at hB hC
  exact hone B (hB.1.trans hA) C (hC.1.trans hA) h

/-- A polytope of positive dimension has a facet. -/
theorem m778_exists_facet {d : ℕ} {S : Finset (Pt778 d)} (hS : 1 ≤ dim778 S) :
    ∃ F, F ⊆ S ∧ supporting778 S F ∧ dim778 F + 1 = dim778 S := by
  classical
  have hne : S.Nonempty := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hS
    exact m778_nonempty_of_dim (show dim778 S = m + 1 by omega)
  obtain ⟨v, hv, hvS⟩ := m778_exists_vertex S.card S rfl hne
  obtain ⟨A, hA, hmax⟩ :=
    (S.powerset.filter fun T => supporting778 S T ∧ T ≠ S).exists_max_image Finset.card
      ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (by simpa using hv), hvS, by
        intro h
        rw [← h, m778_dim_single] at hS
        omega⟩⟩
  obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.1 hA
  have hAS : A ⊆ S := Finset.mem_powerset.1 hA1
  have h1 : dim778 A < dim778 S := m778_dim_lt hAS hA2 hA3
  have h2 : ¬ dim778 A + 2 ≤ dim778 S := by
    intro hd
    obtain ⟨B, -, ⟨hB1, hB2, hB3, hB4, hB5⟩, -, -⟩ := m778_two_between hAS hA2 hd
    have hBP : B ∈ S.powerset.filter fun T => supporting778 S T ∧ T ≠ S :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB1, hB2, hB5⟩
    have h3 := hmax B hBP
    have h4 : A.card < B.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hB3, fun h => hB4 h.symm⟩)
    omega
  exact ⟨A, hAS, hA2, by omega⟩

/-- Faces of every dimension up to the dimension of the polytope. -/
theorem m778_exists_dim_face {d : ℕ} : ∀ (m : ℕ) (S : Finset (Pt778 d)), S.Nonempty → dim778 S = m →
    ∀ j ≤ m, (faces778 S j).Nonempty := by
  intro m
  induction m with
  | zero =>
    intro S hne hd j hj
    exact ⟨S, m778_mem_faces.2 ⟨subset_rfl, m778_self_face hne, by rw [hd]; omega⟩⟩
  | succ n ih =>
    intro S hne hd j hj
    rcases eq_or_lt_of_le hj with h | h
    · exact ⟨S, m778_mem_faces.2 ⟨subset_rfl, m778_self_face hne, by rw [hd, h]⟩⟩
    · obtain ⟨F, hFS, hF, hFd⟩ := m778_exists_facet (S := S) (by omega)
      obtain ⟨G, hG⟩ := ih F hF.1 (by omega) j (by omega)
      obtain ⟨hG1, hG2, hG3⟩ := m778_mem_faces.1 hG
      exact ⟨G, m778_mem_faces.2 ⟨hG1.trans hFS, m778_face_trans hG1 hF hG2, hG3⟩⟩

/-- A small polygon on a three-dimensional polytope in any ambient space. -/
theorem m778_small_face_gen {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 3) :
    ∃ T ∈ faces778 S 2, 3 ≤ m778_f T 0 ∧ m778_f T 0 ≤ 5 := by
  classical
  have hne : S.Nonempty := m778_nonempty_of_dim (show dim778 S = 2 + 1 by omega)
  obtain ⟨f, hinj, hsup, hdim⟩ := m778_transport hS hne
  have hS' : dim778 (S.image f) = 3 := by rw [hdim S subset_rfl, hS]
  obtain ⟨T', hT', h3, h5⟩ := m778_small_face hS'
  obtain ⟨hT1, hT2, hT3⟩ := m778_mem_faces.1 hT'
  have hTS : S.filter (fun x => f x ∈ T') ⊆ S := Finset.filter_subset _ _
  have himg : (S.filter fun x => f x ∈ T').image f = T' := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT1 hz)
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hfs : m778_f (S.filter fun x => f x ∈ T') 0 = m778_f T' 0 := by
    rw [← m778_f_image hinj hsup hdim hTS 0, himg]
  refine ⟨S.filter fun x => f x ∈ T', m778_mem_faces.2 ⟨hTS, ?_, ?_⟩, ?_, ?_⟩
  · exact (hsup S subset_rfl _ hTS).2 (by rw [himg]; exact hT2)
  · rw [← hdim _ hTS, himg]
    exact hT3
  · rw [hfs]; exact h3
  · rw [hfs]; exact h5

/-- A face of a polygon is a vertex, an edge or the whole polygon. -/
theorem m778_polygon_face_dim {d : ℕ} {S W : Finset (Pt778 d)} (hS : dim778 S = 2) (hWS : W ⊆ S)
    (hW : supporting778 S W) : dim778 W = 0 ∨ dim778 W = 1 ∨ W = S := by
  have h1 : dim778 W ≤ 2 := hS ▸ m778_dim_mono hWS
  rcases Nat.lt_or_ge (dim778 W) 1 with h | h
  · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge (dim778 W) 2 with h2 | h2
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (m778_face_full hWS hW (by omega)))

open Classical in
/-- Each vertex of a polygon is on exactly two edges. -/
theorem m778_polygon_degree {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 2) {v : Pt778 d}
    (hv : v ∈ S) (hvS : supporting778 S {v}) :
    ((faces778 S 1).filter fun E => v ∈ E).card = 2 := by
  have hge : ∀ V ∈ faces778 S 0, 2 ≤ ((faces778 S 1).filter fun E => V ⊆ E).card := by
    intro V hV
    obtain ⟨hVS, hVsup, hVd⟩ := m778_mem_faces.1 hV
    obtain ⟨w, hw⟩ := hVsup.1
    have hVw : V = {w} := m778_eq_single hVd hw
    obtain ⟨A, hA, B, hB, hwA, hwB, hAB⟩ := m778_polygon_edges hS (hVS hw) (hVw ▸ hVsup)
    have h1 : ({A, B} : Finset (Finset (Pt778 d))) ⊆ (faces778 S 1).filter fun E => V ⊆ E := by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hA, by rw [hVw]; simpa using hwA⟩
      · exact Finset.mem_filter.2 ⟨hB, by rw [hVw]; simpa using hwB⟩
    have h2 : ({A, B} : Finset (Finset (Pt778 d))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hAB), Finset.card_singleton]
    exact h2 ▸ Finset.card_le_card h1
  have hcount : ∑ V ∈ faces778 S 0, ((faces778 S 1).filter fun E => V ⊆ E).card
      = ∑ E ∈ faces778 S 1, ((faces778 S 0).filter fun V => V ⊆ E).card := by
    have h0 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := fun (V E : Finset (Pt778 d)) => V ⊆ E) (s := faces778 S 0) (t := faces778 S 1)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using h0
  have hedge : ∑ E ∈ faces778 S 1, ((faces778 S 0).filter fun V => V ⊆ E).card
      = 2 * (faces778 S 0).card := by
    have h1 : ∀ E ∈ faces778 S 1, ((faces778 S 0).filter fun V => V ⊆ E).card = 2 := by
      intro E hE
      obtain ⟨hES, hEsup, hEd⟩ := m778_mem_faces.1 hE
      rw [m778_card_below hES hEsup, m778_euler1 hEd]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : m778_f S 0 = m778_f S 1 := m778_euler2 hS
    unfold m778_f at h2
    rw [h2]
  have key : ∀ V ∈ faces778 S 0, ((faces778 S 1).filter fun E => V ⊆ E).card = 2 := by
    intro V hV
    by_contra hne
    have h3 : 3 ≤ ((faces778 S 1).filter fun E => V ⊆ E).card := by
      have := hge V hV
      omega
    have h4 : ∑ W ∈ faces778 S 0, 2 < ∑ W ∈ faces778 S 0,
        ((faces778 S 1).filter fun E => W ⊆ E).card :=
      Finset.sum_lt_sum (fun W hW => hge W hW) ⟨V, hV, by omega⟩
    rw [Finset.sum_const, smul_eq_mul, mul_comm, hcount, hedge] at h4
    omega
  have h5 := key {v} (m778_mem_faces.2 ⟨by simpa using hv, hvS, m778_dim_single v⟩)
  rw [← h5]
  congr 1
  ext E
  simp

/-- The point of the parabola at index `i`. -/
noncomputable def m778_pp (i : ℕ) : Pt778 2 := ![(i : ℝ), (i : ℝ) ^ 2]

/-- The `n` points of a parabola. -/
noncomputable def m778_para (n : ℕ) : Finset (Pt778 2) := (Finset.range n).image m778_pp

theorem m778_pp_inj {i j : ℕ} (h : m778_pp i = m778_pp j) : i = j := by
  have h1 : (i : ℝ) = (j : ℝ) := congrFun h 0
  exact_mod_cast h1

theorem m778_mem_para {n : ℕ} {x : Pt778 2} : x ∈ m778_para n ↔ ∃ i < n, m778_pp i = x := by
  simp [m778_para]

theorem m778_pp_mem {n i : ℕ} (hi : i < n) : m778_pp i ∈ m778_para n := m778_mem_para.2 ⟨i, hi, rfl⟩

theorem m778_para_card (n : ℕ) : (m778_para n).card = n := by
  rw [m778_para, Finset.card_image_of_injective _ fun i j h => m778_pp_inj h, Finset.card_range]

/-- A linear functional on the plane. -/
noncomputable def m778_lin2 (p q : ℝ) : Pt778 2 →ₗ[ℝ] ℝ where
  toFun x := p * x 0 + q * x 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem m778_lin2_pp (p q : ℝ) (i : ℕ) : m778_lin2 p q (m778_pp i) = p * (i : ℝ) + q * (i : ℝ) ^ 2 := by
  simp [m778_lin2, m778_pp]

/-- Every point of the parabola set is a vertex. -/
theorem m778_para_vertex (n : ℕ) {i : ℕ} (_hi : i < n) : supporting778 (m778_para n) {m778_pp i} := by
  refine ⟨⟨_, Finset.mem_singleton_self _⟩, m778_lin2 (2 * i) (-1), (i : ℝ) ^ 2, ?_, ?_⟩
  · rintro x hx
    obtain ⟨j, -, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp]
    nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ))]
  · rintro x hx
    obtain ⟨j, -, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp, Finset.mem_singleton]
    constructor
    · intro h
      rw [m778_pp_inj h]
      ring
    · intro h
      have h1 : ((i : ℝ) - (j : ℝ)) ^ 2 = 0 := by nlinarith
      have h2 : (i : ℝ) = (j : ℝ) := by
        have := sq_eq_zero_iff.1 h1
        linarith
      have h3 : i = j := by exact_mod_cast h2
      rw [h3]

/-- The edge through two consecutive points. -/
theorem m778_para_edge (n : ℕ) {i : ℕ} (_hi : i + 1 < n) :
    supporting778 (m778_para n) {m778_pp i, m778_pp (i + 1)} := by
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, m778_lin2 (2 * i + 1) (-1), (i : ℝ) * ((i : ℝ) + 1), ?_, ?_⟩
  · rintro x hx
    obtain ⟨j, -, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp]
    have key : 0 ≤ ((j : ℝ) - (i : ℝ)) * ((j : ℝ) - (i : ℝ) - 1) := by
      rcases Nat.lt_or_ge i j with h | h
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
        nlinarith
      · have h1 : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
        nlinarith
    nlinarith [key]
  · rintro x hx
    obtain ⟨j, -, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · rw [m778_pp_inj h]; ring
      · have h2 : j = i + 1 := m778_pp_inj h
        rw [h2]; push_cast; ring
    · intro h
      have h1 : ((j : ℝ) - (i : ℝ)) * ((j : ℝ) - (i : ℝ) - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · left
        have h3 : (j : ℝ) = (i : ℝ) := by linarith
        have h4 : j = i := by exact_mod_cast h3
        rw [h4]
      · right
        have h3 : (j : ℝ) = (i : ℝ) + 1 := by linarith
        have h4 : j = i + 1 := by exact_mod_cast h3
        rw [h4]

/-- The edge closing the polygon. -/
theorem m778_para_close (n : ℕ) (hn : 2 ≤ n) : supporting778 (m778_para n) {m778_pp 0, m778_pp (n - 1)} := by
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, m778_lin2 (-(n : ℝ) + 1) 1, 0, ?_, ?_⟩
  · rintro x hx
    obtain ⟨j, hj, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp]
    have h1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  · rintro x hx
    obtain ⟨j, hj, rfl⟩ := m778_mem_para.1 hx
    rw [m778_lin2_pp]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (1 : ℕ) ≤ n := by omega
      push_cast [Nat.cast_sub this]
      ring
    constructor
    · rintro (h | h)
      · have h2 : j = 0 := m778_pp_inj h
        rw [h2]; simp
      · have h2 : j = n - 1 := m778_pp_inj h
        rw [h2, hn1]; ring
    · intro h
      have h1 : (j : ℝ) * ((j : ℝ) - ((n : ℝ) - 1)) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · left
        have h3 : j = 0 := by exact_mod_cast h2
        rw [h3]
      · right
        have h3 : (j : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [hn1]; linarith
        have h4 : j = n - 1 := by exact_mod_cast h3
        rw [h4]

theorem m778_dim_full {d : ℕ} {S : Finset (Pt778 d)}
    (h : ∀ (L : Pt778 d →ₗ[ℝ] ℝ) (a : ℝ), (∀ x ∈ S, L x = a) → L = 0) : dim778 S = d := by
  have htop : vectorSpan ℝ (S : Set (Pt778 d)) = ⊤ := by
    by_contra hne
    obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hL0
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h L 0 (by simp)
    · refine h L (L x) fun y hy => ?_
      have h1 : y -ᵥ x ∈ vectorSpan ℝ (S : Set (Pt778 d)) :=
        vsub_mem_vectorSpan ℝ (by exact_mod_cast hy) (by exact_mod_cast hx)
      have h2 : L (y - x) = 0 := hL h1
      rw [map_sub] at h2
      linarith
  unfold dim778
  rw [htop, finrank_top]
  simp

theorem m778_card_vertices {d : ℕ} {S : Finset (Pt778 d)} (h : ∀ x ∈ S, supporting778 S {x}) :
    m778_f S 0 = S.card := by
  classical
  have h1 : faces778 S 0 = S.image fun x => {x} := by
    ext T
    rw [m778_mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, hv⟩ := h2.1
      exact ⟨v, h1 hv, (m778_eq_single h3 hv).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa using hx, h x hx, m778_dim_single x⟩
  unfold m778_f
  rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- A nonempty face with no nonempty face below it is a vertex. -/
theorem m778_vertex_of_min {d : ℕ} {S W : Finset (Pt778 d)} (hWS : W ⊆ S) (hW : supporting778 S W)
    (hmin : ∀ V, V ⊆ S → supporting778 S V → V ⊆ W → V ≠ W → False) : dim778 W = 0 := by
  classical
  obtain ⟨w, hw, hwW⟩ := m778_exists_vertex W.card W rfl hW.1
  have h1 : supporting778 S {w} := m778_face_trans (by simpa using hw) hW hwW
  by_cases h2 : W = {w}
  · rw [h2, m778_dim_single]
  · exact (hmin {w} (by simpa using hWS hw) h1 (by simpa using hw) fun h => h2 h.symm).elim

/-- An isomorphism of face lattices preserves the number of vertices. -/
theorem m778_same_le {d e : ℕ} {S : Finset (Pt778 d)} {U : Finset (Pt778 e)}
    (E : Lattice778 S ≃o Lattice778 U) : m778_f S 0 ≤ m778_f U 0 := by
  classical
  have hbotS : (∅ : Finset (Pt778 d)) ⊆ S ∧ ((∅ : Finset (Pt778 d)) = ∅ ∨ supporting778 S ∅) :=
    ⟨by simp, Or.inl rfl⟩
  have hbotU : (∅ : Finset (Pt778 e)) ⊆ U ∧ ((∅ : Finset (Pt778 e)) = ∅ ∨ supporting778 U ∅) :=
    ⟨by simp, Or.inl rfl⟩
  have hE0 : E ⟨∅, hbotS⟩ = ⟨∅, hbotU⟩ := by
    have h1 : (⟨∅, hbotS⟩ : Lattice778 S) ≤ E.symm ⟨∅, hbotU⟩ := by
      show (∅ : Finset (Pt778 d)) ⊆ _
      simp
    have h2 := E.monotone h1
    rw [E.apply_symm_apply] at h2
    have h3 : (E ⟨∅, hbotS⟩).val ⊆ (∅ : Finset (Pt778 e)) := h2
    exact Subtype.ext (Finset.subset_empty.1 h3)
  set g : Finset (Pt778 d) → Finset (Pt778 e) := fun T =>
    if h : T ⊆ S ∧ (T = ∅ ∨ supporting778 S T) then (E ⟨T, h⟩).val else ∅ with hg
  have hmem : ∀ T ∈ faces778 S 0, g T ∈ faces778 U 0 := by
    intro T hT
    obtain ⟨hTS, hTsup, hTd⟩ := m778_mem_faces.1 hT
    have hTl : T ⊆ S ∧ (T = ∅ ∨ supporting778 S T) := ⟨hTS, Or.inr hTsup⟩
    have hgT : g T = (E ⟨T, hTl⟩).val := by rw [hg]; simp [hTl]
    obtain ⟨v, hv⟩ := hTsup.1
    have hTv : T = {v} := m778_eq_single hTd hv
    have hne : (E ⟨T, hTl⟩).val ≠ ∅ := by
      intro h
      have h1 : E ⟨T, hTl⟩ = ⟨∅, hbotU⟩ := Subtype.ext h
      rw [← hE0] at h1
      have h2 : (⟨T, hTl⟩ : Lattice778 S) = ⟨∅, hbotS⟩ := E.injective h1
      have h3 : T = ∅ := congrArg Subtype.val h2
      rw [hTv] at h3
      simp at h3
    have hsup : supporting778 U (E ⟨T, hTl⟩).val := by
      rcases (E ⟨T, hTl⟩).2.2 with h | h
      · exact absurd h hne
      · exact h
    rw [hgT, m778_mem_faces]
    refine ⟨(E ⟨T, hTl⟩).2.1, hsup, m778_vertex_of_min (E ⟨T, hTl⟩).2.1 hsup ?_⟩
    intro V hVU hV hVW hVne
    have hVl : V ⊆ U ∧ (V = ∅ ∨ supporting778 U V) := ⟨hVU, Or.inr hV⟩
    have h1 : (⟨V, hVl⟩ : Lattice778 U) ≤ E ⟨T, hTl⟩ := hVW
    have h2 : E.symm ⟨V, hVl⟩ ≤ ⟨T, hTl⟩ := by
      have := E.symm.monotone h1
      rwa [E.symm_apply_apply] at this
    have h3 : (E.symm ⟨V, hVl⟩).val ⊆ T := h2
    rw [hTv, Finset.subset_singleton_iff] at h3
    rcases h3 with h3 | h3
    · have h4 : E.symm ⟨V, hVl⟩ = ⟨∅, hbotS⟩ := Subtype.ext h3
      have h5 : (⟨V, hVl⟩ : Lattice778 U) = E ⟨∅, hbotS⟩ := by
        rw [← h4, E.apply_symm_apply]
      rw [hE0] at h5
      have h6 : V = ∅ := congrArg Subtype.val h5
      exact hV.1.ne_empty h6
    · have h4 : E.symm ⟨V, hVl⟩ = ⟨T, hTl⟩ :=
        Subtype.ext (show (E.symm ⟨V, hVl⟩).val = T from by rw [h3, hTv])
      have h5 : (⟨V, hVl⟩ : Lattice778 U) = E ⟨T, hTl⟩ := by
        rw [← h4, E.apply_symm_apply]
      exact hVne (congrArg Subtype.val h5)
  refine Finset.card_le_card_of_injOn g hmem ?_
  intro T hT T' hT' h
  rw [Finset.mem_coe] at hT hT'
  obtain ⟨hTS, hTsup, hTd⟩ := m778_mem_faces.1 hT
  obtain ⟨hTS', hTsup', hTd'⟩ := m778_mem_faces.1 hT'
  have hTl : T ⊆ S ∧ (T = ∅ ∨ supporting778 S T) := ⟨hTS, Or.inr hTsup⟩
  have hTl' : T' ⊆ S ∧ (T' = ∅ ∨ supporting778 S T') := ⟨hTS', Or.inr hTsup'⟩
  have h1 : (E ⟨T, hTl⟩).val = (E ⟨T', hTl'⟩).val := by
    rw [hg] at h
    simpa [hTl, hTl'] using h
  have h2 : (⟨T, hTl⟩ : Lattice778 S) = ⟨T', hTl'⟩ := E.injective (Subtype.ext h1)
  exact congrArg Subtype.val h2

theorem m778_same_f0 {d e : ℕ} {S : Finset (Pt778 d)} {U : Finset (Pt778 e)} (h : same778 S U) :
    m778_f S 0 = m778_f U 0 := by
  obtain ⟨E⟩ := h
  exact le_antisymm (m778_same_le E) (m778_same_le E.symm)

theorem m778_para_dim {n : ℕ} (hn : 3 ≤ n) : dim778 (m778_para n) = 2 := by
  refine m778_dim_full fun L a h => ?_
  have key : ∀ x : Pt778 2, L x = x 0 * L ![1, 0] + x 1 * L ![0, 1] := by
    intro x
    have hx : x = x 0 • ![(1 : ℝ), 0] + x 1 • ![(0 : ℝ), 1] := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e0 := h (m778_pp 0) (m778_pp_mem (show 0 < n by omega))
  have e1 := h (m778_pp 1) (m778_pp_mem (show 1 < n by omega))
  have e2 := h (m778_pp 2) (m778_pp_mem (show 2 < n by omega))
  rw [key] at e0 e1 e2
  simp only [m778_pp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2
  have hA : L ![1, 0] = 0 := by nlinarith [e0, e1, e2]
  have hB : L ![0, 1] = 0 := by nlinarith [e0, e1, e2]
  refine LinearMap.ext fun x => ?_
  rw [key x, hA, hB]
  simp

theorem m778_para_f0 (n : ℕ) : m778_f (m778_para n) 0 = n := by
  rw [m778_card_vertices, m778_para_card]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := m778_mem_para.1 hx
  exact m778_para_vertex n hi

/-- A finite list of polygons cannot serve every polytope of dimension two. -/
theorem m778_not_two : ¬ listBound778 2 2 := by
  classical
  rintro ⟨L, hL, hmain⟩
  obtain ⟨T, hT, U, hU, hsame⟩ :=
    hmain 2 le_rfl (m778_para (3 + ∑ V ∈ L, m778_f V 0))
      (Finset.card_pos.1 (by rw [m778_para_card]; omega))
      (m778_para_dim (by omega))
  obtain ⟨hTS, hTsup, hTd⟩ := m778_mem_faces.1 hT
  have hTeq : T = m778_para (3 + ∑ V ∈ L, m778_f V 0) :=
    m778_face_full hTS hTsup (by rw [m778_para_dim (show 3 ≤ 3 + ∑ V ∈ L, m778_f V 0 by omega), hTd])
  have h1 : m778_f (m778_para (3 + ∑ V ∈ L, m778_f V 0)) 0 = m778_f U 0 := by
    rw [← hTeq]
    exact m778_same_f0 hsame
  rw [m778_para_f0] at h1
  have h2 : m778_f U 0 ≤ ∑ V ∈ L, m778_f V 0 :=
    Finset.single_le_sum (f := fun V => m778_f V 0) (fun _ _ => Nat.zero_le _) hU
  omega

/-- Two different points give at least dimension one. -/
theorem m778_dim_pos {d : ℕ} {W : Finset (Pt778 d)} {x y : Pt778 d} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : x ≠ y) : 1 ≤ dim778 W := by
  have h1 : (Submodule.span ℝ {x - y} : Submodule ℝ (Pt778 d)) ≤ vectorSpan ℝ (W : Set (Pt778 d)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have := vsub_mem_vectorSpan ℝ (show x ∈ (W : Set (Pt778 d)) from hx)
      (show y ∈ (W : Set (Pt778 d)) from hy)
    simpa using this
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({x - y} : Set (Pt778 d))) = 1 :=
    finrank_span_singleton (sub_ne_zero.2 hxy)
  have h3 := Submodule.finrank_mono h1
  unfold dim778
  exact h2 ▸ h3

open Classical in
/-- The vertices of `P` inside `W`. -/
noncomputable def m778_vst {d : ℕ} (P W : Finset (Pt778 d)) : Finset (Pt778 d) :=
  W.filter fun x => supporting778 P {x}

open Classical in
/-- The smallest face of `Q` whose points are forced by the points of `Z`. -/
noncomputable def m778_gen {d : ℕ} (Q Z : Finset (Pt778 d)) : Finset (Pt778 d) :=
  Q.filter fun y => ∀ (L : Pt778 d →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ x ∈ Q, L x ≤ c) → (∀ z ∈ Z, L z = c) → L y = c

theorem m778_mem_vst {d : ℕ} {P W : Finset (Pt778 d)} {x : Pt778 d} :
    x ∈ m778_vst P W ↔ x ∈ W ∧ supporting778 P {x} := by
  classical
  simp [m778_vst]

theorem m778_mem_gen {d : ℕ} {Q Z : Finset (Pt778 d)} {y : Pt778 d} :
    y ∈ m778_gen Q Z ↔ y ∈ Q ∧ ∀ (L : Pt778 d →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ x ∈ Q, L x ≤ c) → (∀ z ∈ Z, L z = c) → L y = c := by
  classical
  simp [m778_gen]

theorem m778_vst_mono {d : ℕ} {P W W' : Finset (Pt778 d)} (h : W ⊆ W') : m778_vst P W ⊆ m778_vst P W' :=
  fun _ hx => m778_mem_vst.2 ⟨h (m778_mem_vst.1 hx).1, (m778_mem_vst.1 hx).2⟩

theorem m778_vst_subset {d : ℕ} {P W : Finset (Pt778 d)} : m778_vst P W ⊆ W :=
  fun _ hx => (m778_mem_vst.1 hx).1

theorem m778_gen_mono {d : ℕ} {Q Z Z' : Finset (Pt778 d)} (h : Z ⊆ Z') : m778_gen Q Z ⊆ m778_gen Q Z' :=
  fun _y hy => m778_mem_gen.2 ⟨(m778_mem_gen.1 hy).1, fun L c hL hZ =>
    (m778_mem_gen.1 hy).2 L c hL fun z hz => hZ z (h hz)⟩

theorem m778_gen_subset {d : ℕ} {Q Z : Finset (Pt778 d)} : m778_gen Q Z ⊆ Q :=
  fun _y hy => (m778_mem_gen.1 hy).1

theorem m778_vst_empty {d : ℕ} {P : Finset (Pt778 d)} : m778_vst P (∅ : Finset (Pt778 d)) = ∅ := by
  classical
  simp [m778_vst]

/-- The number of vertices inside a face. -/
theorem m778_vst_card {d : ℕ} {Q W : Finset (Pt778 d)} (hWQ : W ⊆ Q) (hW : supporting778 Q W) :
    (m778_vst Q W).card = m778_f W 0 := by
  classical
  have h1 : faces778 W 0 = (m778_vst Q W).image fun x => {x} := by
    ext T
    rw [m778_mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, hv⟩ := h2.1
      refine ⟨v, m778_mem_vst.2 ⟨h1 hv, ?_⟩, (m778_eq_single h3 hv).symm⟩
      exact m778_face_trans (by simpa using h1 hv) hW ((m778_eq_single h3 hv) ▸ h2)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxW, hxv⟩ := m778_mem_vst.1 hx
      exact m778_mem_faces.1 ((m778_faces_below hWQ hW).2
        ⟨m778_mem_faces.2 ⟨by simpa using hWQ hxW, hxv, m778_dim_single x⟩, by simpa using hxW⟩)
  unfold m778_f
  rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective]

theorem m778_exists_vertex_ne {d : ℕ} {Q : Finset (Pt778 d)} (hQ : 2 ≤ m778_f Q 0) (y : Pt778 d) :
    ∃ v ∈ Q, supporting778 Q {v} ∧ v ≠ y := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 (show 1 < (faces778 Q 0).card by
    unfold m778_f at hQ; omega)
  obtain ⟨hA1, hA2, hA3⟩ := m778_mem_faces.1 hA
  obtain ⟨hB1, hB2, hB3⟩ := m778_mem_faces.1 hB
  obtain ⟨a, ha⟩ := hA2.1
  obtain ⟨b, hb⟩ := hB2.1
  have hAa : A = {a} := m778_eq_single hA3 ha
  have hBb : B = {b} := m778_eq_single hB3 hb
  have hab : a ≠ b := by
    intro h
    exact hAB (by rw [hAa, hBb, h])
  by_cases hay : a = y
  · exact ⟨b, hB1 hb, hBb ▸ hB2, by rw [← hay]; exact fun h => hab h.symm⟩
  · exact ⟨a, hA1 ha, hAa ▸ hA2, hay⟩

theorem m778_gen_empty {d : ℕ} {Q : Finset (Pt778 d)} (hQ : dim778 Q = 2) :
    m778_gen Q (∅ : Finset (Pt778 d)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hyQ, hgen⟩ := m778_mem_gen.1 hy
  obtain ⟨v, hvQ, hv, hvy⟩ := m778_exists_vertex_ne (Q := Q) (by have := m778_polygon_three hQ; omega) y
  obtain ⟨-, L, c, hL, hLv⟩ := hv
  have h1 : L y = c := hgen L c hL (by simp)
  have h2 : y ∈ ({v} : Finset (Pt778 d)) := (hLv y hyQ).2 h1
  exact hvy (Finset.mem_singleton.1 h2).symm

theorem m778_gen_vertex {d : ℕ} {Q : Finset (Pt778 d)} {v : Pt778 d} (hvQ : v ∈ Q)
    (hv : supporting778 Q {v}) : m778_gen Q {v} = {v} := by
  obtain ⟨-, L, c, hL, hLv⟩ := hv
  have hLvc : L v = c := (hLv v hvQ).1 (Finset.mem_singleton_self v)
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨hyQ, hgen⟩ := m778_mem_gen.1 hy
    exact (hLv y hyQ).2 (hgen L c hL (by simpa using hLvc))
  · intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact m778_mem_gen.2 ⟨hvQ, fun M b hM hZ => hZ y (Finset.mem_singleton_self y)⟩

theorem m778_gen_edge {d : ℕ} {Q F : Finset (Pt778 d)} (hQ : dim778 Q = 2) (hF : F ∈ faces778 Q 1) :
    m778_gen Q (m778_vst Q F) = F := by
  classical
  obtain ⟨hFQ, hFsup, hFd⟩ := m778_mem_faces.1 hF
  obtain ⟨hFne, L, c, hL, hLF⟩ := id hFsup
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨hyQ, hgen⟩ := m778_mem_gen.1 hy
    refine (hLF y hyQ).2 (hgen L c hL fun z hz => ?_)
    exact (hLF z (hFQ (m778_mem_vst.1 hz).1)).1 (m778_mem_vst.1 hz).1
  · intro y hy
    refine m778_mem_gen.2 ⟨hFQ hy, fun M b hM hZ => ?_⟩
    have hcard : (m778_vst Q F).card = 2 := by rw [m778_vst_card hFQ hFsup, m778_euler1 hFd]
    obtain ⟨u, w, huw, hvst⟩ := Finset.card_eq_two.1 hcard
    have huF : u ∈ F := (m778_mem_vst.1 (by rw [hvst]; exact Finset.mem_insert_self u {w})).1
    have hwF : w ∈ F := (m778_mem_vst.1 (by rw [hvst]; simp)).1
    have hMu : M u = b := hZ u (by rw [hvst]; exact Finset.mem_insert_self u {w})
    have hMw : M w = b := hZ w (by rw [hvst]; simp)
    set D := F.filter fun x => M x = b with hD
    have hDF : D ⊆ F := Finset.filter_subset _ _
    have hDsup : supporting778 F D := by
      refine ⟨⟨u, Finset.mem_filter.2 ⟨huF, hMu⟩⟩, M, b, fun x hx => hM x (hFQ hx), ?_⟩
      intro x hx
      simp [hD, hx]
    have hDdim : 1 ≤ dim778 D :=
      m778_dim_pos (Finset.mem_filter.2 ⟨huF, hMu⟩) (Finset.mem_filter.2 ⟨hwF, hMw⟩) huw
    have hDeq : D = F := m778_face_full hDF hDsup (by omega)
    have : y ∈ D := hDeq ▸ hy
    exact (Finset.mem_filter.1 this).2

theorem m778_gen_top {d : ℕ} {Q : Finset (Pt778 d)} (hQ : dim778 Q = 2) : m778_gen Q (m778_vst Q Q) = Q := by
  classical
  have hQne : Q.Nonempty := m778_nonempty_of_dim (show dim778 Q = 1 + 1 by omega)
  apply Finset.Subset.antisymm m778_gen_subset
  intro y hy
  refine m778_mem_gen.2 ⟨hy, fun M b hM hZ => ?_⟩
  set D := Q.filter fun x => M x = b with hD
  have hDQ : D ⊆ Q := Finset.filter_subset _ _
  have hvQ : m778_vst Q D = m778_vst Q Q := by
    apply Finset.Subset.antisymm (m778_vst_mono hDQ)
    intro v hv
    obtain ⟨hvQ', hvsup⟩ := m778_mem_vst.1 hv
    exact m778_mem_vst.2 ⟨Finset.mem_filter.2 ⟨hvQ', hZ v hv⟩, hvsup⟩
  have hDne : D.Nonempty := by
    obtain ⟨v, hvQ', hvsup, -⟩ := m778_exists_vertex_ne (Q := Q) (by have := m778_polygon_three hQ; omega) y
    exact ⟨v, Finset.mem_filter.2 ⟨hvQ', hZ v (m778_mem_vst.2 ⟨hvQ', hvsup⟩)⟩⟩
  have hDsup : supporting778 Q D := by
    refine ⟨hDne, M, b, hM, ?_⟩
    intro x hx
    simp [hD, hx]
  have h3 : 3 ≤ m778_f D 0 := by
    rw [← m778_vst_card hDQ hDsup, hvQ, m778_vst_card subset_rfl (m778_self_face hQne)]
    exact m778_polygon_three hQ
  have hDdim : 2 ≤ dim778 D := by
    by_contra hcon
    interval_cases h : dim778 D
    · rw [m778_f_top hDne h] at h3; omega
    · rw [m778_euler1 h] at h3; omega
  have hDeq : D = Q := m778_face_full hDQ hDsup (by omega)
  have : y ∈ D := hDeq ▸ hy
  exact (Finset.mem_filter.1 this).2

/-- Every face is generated by the vertices it contains. -/
theorem m778_gen_vst {d : ℕ} {Q W : Finset (Pt778 d)} (hQ : dim778 Q = 2) (hWQ : W ⊆ Q)
    (hW : W = ∅ ∨ supporting778 Q W) : m778_gen Q (m778_vst Q W) = W := by
  rcases hW with rfl | hW
  · rw [m778_vst_empty]
    exact m778_gen_empty hQ
  · rcases m778_polygon_face_dim hQ hWQ hW with h | h | h
    · obtain ⟨v, hv⟩ := hW.1
      have hWv : W = {v} := m778_eq_single h hv
      have hvst : m778_vst Q W = {v} := by
        apply Finset.Subset.antisymm
        · intro x hx
          rw [← hWv]
          exact (m778_mem_vst.1 hx).1
        · intro x hx
          rw [Finset.mem_singleton] at hx
          subst hx
          exact m778_mem_vst.2 ⟨hv, hWv ▸ hW⟩
      rw [hvst, hWv]
      exact m778_gen_vertex (hWQ hv) (hWv ▸ hW)
    · exact m778_gen_edge hQ (m778_mem_faces.2 ⟨hWQ, hW, h⟩)
    · subst h
      exact m778_gen_top hQ

theorem m778_vst_singleton {d : ℕ} {P : Finset (Pt778 d)} {v : Pt778 d} (hv : supporting778 P {v}) :
    m778_vst P {v} = {v} := by
  apply Finset.Subset.antisymm m778_vst_subset
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  exact m778_mem_vst.2 ⟨Finset.mem_singleton_self _, hv⟩

/-- A bijection of vertices that matches the edges gives an isomorphism of face lattices. -/
theorem m778_poly_iso {a b : ℕ} {P : Finset (Pt778 a)} {Q : Finset (Pt778 b)}
    (hP : dim778 P = 2) (hQ : dim778 Q = 2) (φ : Pt778 a → Pt778 b)
    (hinj : ∀ x ∈ m778_vst P P, ∀ y ∈ m778_vst P P, φ x = φ y → x = y)
    (himg : (m778_vst P P).image φ = m778_vst Q Q)
    (hEd : ∀ E ∈ faces778 P 1, ∃ F ∈ faces778 Q 1, (m778_vst P E).image φ = m778_vst Q F)
    (hEu : ∀ F ∈ faces778 Q 1, ∃ E ∈ faces778 P 1, (m778_vst P E).image φ = m778_vst Q F) :
    same778 P Q := by
  classical
  have hPne : P.Nonempty := m778_nonempty_of_dim (show dim778 P = 1 + 1 by omega)
  have hQne : Q.Nonempty := m778_nonempty_of_dim (show dim778 Q = 1 + 1 by omega)
  have star : ∀ W : Finset (Pt778 a), W ⊆ P → (W = ∅ ∨ supporting778 P W) →
      ∃ W' : Finset (Pt778 b), W' ⊆ Q ∧ (W' = ∅ ∨ supporting778 Q W') ∧
        (m778_vst P W).image φ = m778_vst Q W' := by
    intro W hWP hW
    rcases hW with rfl | hW
    · exact ⟨∅, by simp, Or.inl rfl, by rw [m778_vst_empty, m778_vst_empty, Finset.image_empty]⟩
    · rcases m778_polygon_face_dim hP hWP hW with h | h | h
      · obtain ⟨v, hv⟩ := hW.1
        have hWv : W = {v} := m778_eq_single h hv
        have hvvst : v ∈ m778_vst P P := m778_mem_vst.2 ⟨hWP hv, hWv ▸ hW⟩
        have hφv : φ v ∈ m778_vst Q Q := himg ▸ Finset.mem_image_of_mem φ hvvst
        obtain ⟨hφvQ, hφvsup⟩ := m778_mem_vst.1 hφv
        refine ⟨{φ v}, by simpa using hφvQ, Or.inr hφvsup, ?_⟩
        rw [hWv, m778_vst_singleton (hWv ▸ hW), Finset.image_singleton, m778_vst_singleton hφvsup]
      · obtain ⟨F, hF, hFeq⟩ := hEd W (m778_mem_faces.2 ⟨hWP, hW, h⟩)
        obtain ⟨hFQ, hFsup, -⟩ := m778_mem_faces.1 hF
        exact ⟨F, hFQ, Or.inr hFsup, hFeq⟩
      · subst h
        exact ⟨Q, subset_rfl, Or.inr (m778_self_face hQne), himg⟩
  have key : ∀ x : Lattice778 P, ∃ W' : Finset (Pt778 b), W' ⊆ Q ∧
      (W' = ∅ ∨ supporting778 Q W') ∧ m778_gen Q ((m778_vst P x.val).image φ) = W' ∧
      m778_vst Q W' = (m778_vst P x.val).image φ := by
    intro x
    obtain ⟨W', h1, h2, h3⟩ := star x.val x.2.1 x.2.2
    exact ⟨W', h1, h2, by rw [h3, m778_gen_vst hQ h1 h2], h3.symm⟩
  set m : Lattice778 P → Lattice778 Q := fun x =>
    ⟨m778_gen Q ((m778_vst P x.val).image φ), by
      obtain ⟨W', h1, h2, h3, -⟩ := key x
      rw [h3]
      exact ⟨h1, h2⟩⟩ with hm
  have mdef : ∀ x : Lattice778 P, (m x).val = m778_gen Q ((m778_vst P x.val).image φ) := fun _ => rfl
  have hmono : ∀ x y : Lattice778 P, m x ≤ m y ↔ x ≤ y := by
    intro x y
    constructor
    · intro h
      obtain ⟨Wx, hx1, hx2, hx3, hx4⟩ := key x
      obtain ⟨Wy, hy1, hy2, hy3, hy4⟩ := key y
      have h1 : Wx ⊆ Wy := by
        have h0 : (m x).val ⊆ (m y).val := h
        rw [mdef, mdef, hx3, hy3] at h0
        exact h0
      have h2 : (m778_vst P x.val).image φ ⊆ (m778_vst P y.val).image φ := by
        rw [← hx4, ← hy4]
        exact m778_vst_mono h1
      have h3 : m778_vst P x.val ⊆ m778_vst P y.val := by
        intro z hz
        obtain ⟨z', hz', hzz⟩ := Finset.mem_image.1 (h2 (Finset.mem_image_of_mem φ hz))
        have h4 : z = z' := hinj z (m778_vst_mono x.2.1 hz) z' (m778_vst_mono y.2.1 hz') hzz.symm
        exact h4 ▸ hz'
      show x.val ⊆ y.val
      rw [← m778_gen_vst hP x.2.1 x.2.2, ← m778_gen_vst hP y.2.1 y.2.2]
      exact m778_gen_mono h3
    · intro h
      show (m x).val ⊆ (m y).val
      rw [mdef, mdef]
      exact m778_gen_mono (Finset.image_subset_image (m778_vst_mono h))
  have hsurj : Function.Surjective m := by
    intro z
    rcases z.2.2 with h | h
    · refine ⟨⟨∅, by simp, Or.inl rfl⟩, Subtype.ext ?_⟩
      rw [mdef]
      show m778_gen Q ((m778_vst P (∅ : Finset (Pt778 a))).image φ) = z.val
      rw [m778_vst_empty, Finset.image_empty, m778_gen_empty hQ, h]
    · rcases m778_polygon_face_dim hQ z.2.1 h with h2 | h2 | h2
      · obtain ⟨u, hu⟩ := h.1
        have hzu : z.val = {u} := m778_eq_single h2 hu
        have huvst : u ∈ m778_vst Q Q := m778_mem_vst.2 ⟨z.2.1 hu, hzu ▸ h⟩
        rw [← himg] at huvst
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.1 huvst
        obtain ⟨hvP, hvsup⟩ := m778_mem_vst.1 hv
        refine ⟨⟨{v}, by simpa using hvP, Or.inr hvsup⟩, Subtype.ext ?_⟩
        rw [mdef]
        show m778_gen Q ((m778_vst P {v}).image φ) = z.val
        rw [m778_vst_singleton hvsup, Finset.image_singleton, hvu, hzu]
        exact m778_gen_vertex (z.2.1 hu) (hzu ▸ h)
      · obtain ⟨E, hE1, hEeq⟩ := hEu z.val (m778_mem_faces.2 ⟨z.2.1, h, h2⟩)
        obtain ⟨hEP, hEsup, -⟩ := m778_mem_faces.1 hE1
        refine ⟨⟨E, hEP, Or.inr hEsup⟩, Subtype.ext ?_⟩
        rw [mdef]
        show m778_gen Q ((m778_vst P E).image φ) = z.val
        rw [hEeq, m778_gen_vst hQ z.2.1 z.2.2]
      · refine ⟨⟨P, subset_rfl, Or.inr (m778_self_face hPne)⟩, Subtype.ext ?_⟩
        rw [mdef]
        show m778_gen Q ((m778_vst P P).image φ) = z.val
        rw [himg, h2, m778_gen_top hQ]
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff m hmono) hsurj⟩

theorem m778_dim_pair {d : ℕ} {x y : Pt778 d} (h : x ≠ y) : dim778 ({x, y} : Finset (Pt778 d)) = 1 := by
  unfold dim778
  have h1 : (({x, y} : Finset (Pt778 d)) : Set (Pt778 d)) = {x, y} := by simp
  rw [h1, vectorSpan_pair, finrank_span_singleton (by simpa using sub_ne_zero.2 h)]

theorem m778_succ_mod_ne {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : (i + 1) % n ≠ i := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h1 : i + 1 = n := by omega
    rw [h1, Nat.mod_self]; omega

/-- Every point of the parabola set is a vertex of it. -/
theorem m778_para_vst (n : ℕ) : m778_vst (m778_para n) (m778_para n) = m778_para n := by
  apply Finset.Subset.antisymm m778_vst_subset
  intro x hx
  obtain ⟨i, hi, rfl⟩ := m778_mem_para.1 hx
  exact m778_mem_vst.2 ⟨hx, m778_para_vertex n hi⟩

/-- The pairs of consecutive points are the edges of the parabola polygon. -/
theorem m778_para_edges {n : ℕ} (hn : 3 ≤ n) :
    faces778 (m778_para n) 1 = (Finset.range n).image fun i => ({m778_pp i, m778_pp ((i + 1) % n)} :
      Finset (Pt778 2)) := by
  classical
  have hsub : ((Finset.range n).image fun i => ({m778_pp i, m778_pp ((i + 1) % n)} : Finset (Pt778 2)))
      ⊆ faces778 (m778_para n) 1 := by
    intro E hE
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hE
    rw [Finset.mem_range] at hi
    have hne : m778_pp i ≠ m778_pp ((i + 1) % n) := fun h =>
      m778_succ_mod_ne (n := n) (by omega) hi (m778_pp_inj h).symm
    refine m778_mem_faces.2 ⟨?_, ?_, m778_dim_pair hne⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact m778_pp_mem hi
      · exact m778_pp_mem (Nat.mod_lt _ (by omega))
    · rcases Nat.lt_or_ge (i + 1) n with h2 | h2
      · rw [Nat.mod_eq_of_lt h2]
        exact m778_para_edge n h2
      · have h3 : (i + 1) % n = 0 := by
          have : i + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [h3]
        have h4 : i = n - 1 := by omega
        rw [h4, Finset.pair_comm]
        exact m778_para_close n (by omega)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hcard : ((Finset.range n).image fun i => ({m778_pp i, m778_pp ((i + 1) % n)} :
      Finset (Pt778 2))).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at h
    have h1 : m778_pp i ∈ ({m778_pp j, m778_pp ((j + 1) % n)} : Finset (Pt778 2)) := by
      rw [← h]
      exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact m778_pp_inj h1
    · exfalso
      have h2 : i = (j + 1) % n := m778_pp_inj h1
      have h3 : m778_pp j ∈ ({m778_pp i, m778_pp ((i + 1) % n)} : Finset (Pt778 2)) := by
        rw [h]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h3 | h3
      · have h5 := m778_pp_inj h3
        exact m778_succ_mod_ne (n := n) (by omega) hj (by omega)
      · have h4 : j = (i + 1) % n := m778_pp_inj h3
        rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1 <;> rcases Nat.lt_or_ge (j + 1) n with hj1 | hj1
        · rw [Nat.mod_eq_of_lt hi1] at h4
          rw [Nat.mod_eq_of_lt hj1] at h2
          omega
        · have hj2 : j + 1 = n := by omega
          rw [hj2, Nat.mod_self] at h2
          rw [Nat.mod_eq_of_lt hi1] at h4
          omega
        · have hi2 : i + 1 = n := by omega
          rw [hi2, Nat.mod_self] at h4
          rw [Nat.mod_eq_of_lt hj1] at h2
          omega
        · have hi2 : i + 1 = n := by omega
          have hj2 : j + 1 = n := by omega
          rw [hj2, Nat.mod_self] at h2
          omega
  rw [hcard]
  have h5 : m778_f (m778_para n) 1 = n := by
    rw [← m778_euler2 (m778_para_dim hn), m778_para_f0]
  unfold m778_f at h5
  omega

/-- Two vertices joined by an edge. -/
def m778_adj778 {d : ℕ} (P : Finset (Pt778 d)) (v w : Pt778 d) : Prop :=
  ∃ E ∈ faces778 P 1, m778_vst P E = {v, w}

theorem m778_adj_symm {d : ℕ} {P : Finset (Pt778 d)} {v w : Pt778 d} (h : m778_adj778 P v w) :
    m778_adj778 P w v := by
  obtain ⟨E, hE, hvst⟩ := h
  exact ⟨E, hE, by rw [hvst, Finset.pair_comm]⟩

theorem m778_vst_pair_card {d : ℕ} {P E : Finset (Pt778 d)} (hE : E ∈ faces778 P 1) :
    (m778_vst P E).card = 2 := by
  obtain ⟨hEP, hEsup, hEd⟩ := m778_mem_faces.1 hE
  rw [m778_vst_card hEP hEsup, m778_euler1 hEd]

theorem m778_adj_ne {d : ℕ} {P : Finset (Pt778 d)} {v w : Pt778 d} (h : m778_adj778 P v w) : v ≠ w := by
  obtain ⟨E, hE, hvst⟩ := h
  intro hvw
  have h1 := m778_vst_pair_card hE
  rw [hvst, hvw] at h1
  simp at h1

theorem m778_adj_mem {d : ℕ} {P : Finset (Pt778 d)} {v w : Pt778 d} (h : m778_adj778 P v w) :
    w ∈ m778_vst P P := by
  obtain ⟨E, hE, hvst⟩ := h
  obtain ⟨hEP, -, -⟩ := m778_mem_faces.1 hE
  have : w ∈ m778_vst P E := by rw [hvst]; simp
  exact m778_vst_mono hEP this

theorem m778_adj_gen {d : ℕ} {P : Finset (Pt778 d)} {v w : Pt778 d} (hP : dim778 P = 2)
    (h : m778_adj778 P v w) : m778_gen P ({v, w} : Finset (Pt778 d)) ∈ faces778 P 1 ∧
      m778_vst P (m778_gen P ({v, w} : Finset (Pt778 d))) = {v, w} := by
  obtain ⟨E, hE, hvst⟩ := h
  obtain ⟨hEP, hEsup, hEd⟩ := m778_mem_faces.1 hE
  have h1 : m778_gen P ({v, w} : Finset (Pt778 d)) = E := by
    rw [← hvst, m778_gen_vst hP hEP (Or.inr hEsup)]
  rw [h1]
  exact ⟨hE, hvst⟩

/-- A face of dimension one through a vertex has a second vertex. -/
theorem m778_edge_other {d : ℕ} {P E : Finset (Pt778 d)} (hE : E ∈ faces778 P 1) {v : Pt778 d}
    (hv : v ∈ m778_vst P E) : ∃ w, w ≠ v ∧ m778_vst P E = {v, w} := by
  obtain ⟨x, y, hxy, hvst⟩ := Finset.card_eq_two.1 (m778_vst_pair_card hE)
  rw [hvst] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y, fun h => hxy h.symm, hvst⟩
  · exact ⟨x, hxy, by rw [hvst, Finset.pair_comm]⟩

open Classical in
/-- A vertex of a polygon has exactly two neighbours. -/
theorem m778_nbrs_card {d : ℕ} {P : Finset (Pt778 d)} (hP : dim778 P = 2) {v : Pt778 d}
    (hv : v ∈ m778_vst P P) : ((m778_vst P P).filter fun w => m778_adj778 P v w).card = 2 := by
  obtain ⟨hvP, hvsup⟩ := m778_mem_vst.1 hv
  rw [← m778_polygon_degree hP hvP hvsup]
  refine Finset.card_bij (fun w _ => m778_gen P ({v, w} : Finset (Pt778 d))) ?_ ?_ ?_
  · intro w hw
    obtain ⟨-, hadj⟩ := Finset.mem_filter.1 hw
    obtain ⟨h1, h2⟩ := m778_adj_gen hP hadj
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    have : v ∈ m778_vst P (m778_gen P ({v, w} : Finset (Pt778 d))) := by rw [h2]; simp
    exact m778_vst_subset this
  · intro w hw w' hw' h
    obtain ⟨-, hadj⟩ := Finset.mem_filter.1 hw
    obtain ⟨-, hadj'⟩ := Finset.mem_filter.1 hw'
    obtain ⟨-, h2⟩ := m778_adj_gen hP hadj
    obtain ⟨-, h2'⟩ := m778_adj_gen hP hadj'
    rw [h] at h2
    rw [h2'] at h2
    have h3 : w ∈ ({v, w'} : Finset (Pt778 d)) := by
      rw [h2]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with h3 | h3
    · exact absurd h3.symm (m778_adj_ne hadj)
    · exact h3
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.1 hE
    have hvE : v ∈ m778_vst P E := m778_mem_vst.2 ⟨hE2, hvsup⟩
    obtain ⟨w, hwv, hvst⟩ := m778_edge_other hE1 hvE
    have hadj : m778_adj778 P v w := ⟨E, hE1, hvst⟩
    refine ⟨w, Finset.mem_filter.2 ⟨m778_adj_mem hadj, hadj⟩, ?_⟩
    obtain ⟨-, h2⟩ := m778_adj_gen hP hadj
    obtain ⟨hEP, hEsup, -⟩ := m778_mem_faces.1 hE1
    rw [← hvst, m778_gen_vst hP hEP (Or.inr hEsup)]

open Classical in
/-- Two different neighbours are all the neighbours. -/
theorem m778_nbrs_eq {d : ℕ} {P : Finset (Pt778 d)} (hP : dim778 P = 2) {v a b : Pt778 d}
    (hv : v ∈ m778_vst P P) (ha : m778_adj778 P v a) (hb : m778_adj778 P v b) (hab : a ≠ b) :
    ((m778_vst P P).filter fun w => m778_adj778 P v w) = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨m778_adj_mem ha, ha⟩
    · exact Finset.mem_filter.2 ⟨m778_adj_mem hb, hb⟩
  · rw [m778_nbrs_card hP hv, Finset.card_insert_of_notMem (by simpa using hab),
      Finset.card_singleton]

open Classical in
theorem m778_not_adj {d : ℕ} {P : Finset (Pt778 d)} (hP : dim778 P = 2) {v a b c : Pt778 d}
    (hv : v ∈ m778_vst P P) (ha : m778_adj778 P v a) (hb : m778_adj778 P v b) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) : ¬ m778_adj778 P v c := by
  intro hc
  have h1 : c ∈ ((m778_vst P P).filter fun w => m778_adj778 P v w) :=
    Finset.mem_filter.2 ⟨m778_adj_mem hc, hc⟩
  rw [m778_nbrs_eq hP hv ha hb hab] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1
  · exact hca h1
  · exact hcb h1

open Classical in
/-- A vertex has a neighbour other than a given one. -/
theorem m778_other_nbr {d : ℕ} {P : Finset (Pt778 d)} (hP : dim778 P = 2) {v a : Pt778 d}
    (hv : v ∈ m778_vst P P) (ha : m778_adj778 P v a) : ∃ b, m778_adj778 P v b ∧ b ≠ a := by
  by_contra hcon
  push Not at hcon
  have h1 : ((m778_vst P P).filter fun w => m778_adj778 P v w) ⊆ {a} := by
    intro x hx
    obtain ⟨-, hadj⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_singleton.2 (hcon x hadj)
  have h2 := Finset.card_le_card h1
  rw [m778_nbrs_card hP hv, Finset.card_singleton] at h2
  omega

open Classical in
/-- Every vertex has a neighbour. -/
theorem m778_some_nbr {d : ℕ} {P : Finset (Pt778 d)} (hP : dim778 P = 2) {v : Pt778 d}
    (hv : v ∈ m778_vst P P) : ∃ a, m778_adj778 P v a := by
  have h1 := m778_nbrs_card hP hv
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < ((m778_vst P P).filter fun w => m778_adj778 P v w).card by
    omega)
  exact ⟨a, (Finset.mem_filter.1 ha).2⟩

theorem m778_vst_of_sub {d : ℕ} {P W : Finset (Pt778 d)} (h : W ⊆ m778_vst P P) : m778_vst P W = W := by
  apply Finset.Subset.antisymm m778_vst_subset
  intro x hx
  exact m778_mem_vst.2 ⟨hx, (m778_mem_vst.1 (h hx)).2⟩

open Classical in
/-- A polygon whose vertices are listed in cyclic order has the lattice of the standard one. -/
theorem m778_cycle_iso {a : ℕ} {P : Finset (Pt778 a)} {n : ℕ} (hn : 3 ≤ n) (hP : dim778 P = 2)
    (vrt : ℕ → Pt778 a) (hcard : (m778_vst P P).card = n)
    (hvv : m778_vst P P = (Finset.range n).image vrt)
    (hadj : ∀ i, i < n → m778_adj778 P (vrt i) (vrt ((i + 1) % n))) :
    same778 P (m778_para n) := by
  classical
  have hvi : ∀ i, i < n → ∀ j, j < n → vrt i = vrt j → i = j := by
    have h1 : ((Finset.range n).image vrt).card = (Finset.range n).card := by
      rw [← hvv, hcard, Finset.card_range]
    have h2 := Finset.injOn_of_card_image_eq h1
    intro i hi j hj h
    exact h2 (by simp [hi]) (by simp [hj]) h
  set φ : Pt778 a → Pt778 2 := fun x =>
    if h : ∃ i, i < n ∧ vrt i = x then m778_pp (Nat.find h) else m778_pp 0 with hφdef
  have hφ : ∀ i, i < n → φ (vrt i) = m778_pp i := by
    intro i hi
    have h : ∃ j, j < n ∧ vrt j = vrt i := ⟨i, hi, rfl⟩
    rw [hφdef]
    simp only [dif_pos h]
    congr 1
    obtain ⟨hj1, hj2⟩ := Nat.find_spec h
    exact hvi _ hj1 i hi hj2
  have hvert : ∀ i, i < n → vrt i ∈ m778_vst P P := by
    intro i hi
    rw [hvv]
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  have hpara : ∀ W : Finset (Pt778 2), W ⊆ m778_para n → m778_vst (m778_para n) W = W := by
    intro W hW
    exact m778_vst_of_sub (by rw [m778_para_vst]; exact hW)
  have hpair : ∀ i, i < n → ({vrt i, vrt ((i + 1) % n)} : Finset (Pt778 a)) ⊆ m778_vst P P := by
    intro i hi x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hvert i hi
    · exact hvert _ (Nat.mod_lt _ (by omega))
  have himage : ∀ i, i < n →
      (({vrt i, vrt ((i + 1) % n)} : Finset (Pt778 a)).image φ)
        = ({m778_pp i, m778_pp ((i + 1) % n)} : Finset (Pt778 2)) := by
    intro i hi
    rw [Finset.image_insert, Finset.image_singleton, hφ i hi,
      hφ _ (Nat.mod_lt _ (by omega))]
  have hpairp : ∀ i, i < n → ({m778_pp i, m778_pp ((i + 1) % n)} : Finset (Pt778 2)) ⊆ m778_para n := by
    intro i hi x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact m778_pp_mem hi
    · exact m778_pp_mem (Nat.mod_lt _ (by omega))
  have hcyc : ∀ i, i < n → ∀ j, j < n → i = (j + 1) % n → j = (i + 1) % n → False := by
    intro i hi j hj h1 h2
    rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1 <;> rcases Nat.lt_or_ge (j + 1) n with hj1 | hj1
    · rw [Nat.mod_eq_of_lt hi1] at h2
      rw [Nat.mod_eq_of_lt hj1] at h1
      omega
    · have hj2 : j + 1 = n := by omega
      rw [hj2, Nat.mod_self] at h1
      rw [Nat.mod_eq_of_lt hi1] at h2
      omega
    · have hi2 : i + 1 = n := by omega
      rw [hi2, Nat.mod_self] at h2
      rw [Nat.mod_eq_of_lt hj1] at h1
      omega
    · have hi2 : i + 1 = n := by omega
      have hj2 : j + 1 = n := by omega
      rw [hj2, Nat.mod_self] at h1
      omega
  have hpi : ∀ i, i < n → ∀ j, j < n →
      ({vrt i, vrt ((i + 1) % n)} : Finset (Pt778 a)) = {vrt j, vrt ((j + 1) % n)} → i = j := by
    intro i hi j hj h
    have h1 : vrt i ∈ ({vrt j, vrt ((j + 1) % n)} : Finset (Pt778 a)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact hvi i hi j hj h1
    · exfalso
      have h2 : i = (j + 1) % n := hvi i hi _ (Nat.mod_lt _ (by omega)) h1
      have h3 : vrt j ∈ ({vrt i, vrt ((i + 1) % n)} : Finset (Pt778 a)) := by
        rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h3 | h3
      · have h4 : j = i := hvi j hj i hi h3
        exact m778_succ_mod_ne (n := n) (by omega) hj (by omega)
      · exact hcyc i hi j hj h2 (hvi j hj _ (Nat.mod_lt _ (by omega)) h3)
  have hall : ∀ E ∈ faces778 P 1, ∃ i, i < n ∧
      m778_vst P E = ({vrt i, vrt ((i + 1) % n)} : Finset (Pt778 a)) := by
    intro E hE
    have hsub : ((Finset.range n).image fun i => m778_gen P ({vrt i, vrt ((i + 1) % n)} :
        Finset (Pt778 a))) ⊆ faces778 P 1 := by
      intro F hF
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
      exact (m778_adj_gen hP (hadj i (Finset.mem_range.1 hi))).1
    have hcardE : ((Finset.range n).image fun i => m778_gen P ({vrt i, vrt ((i + 1) % n)} :
        Finset (Pt778 a))).card = n := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj h
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      dsimp only at h
      have h1 := (m778_adj_gen hP (hadj i hi)).2
      have h2 := (m778_adj_gen hP (hadj j hj)).2
      rw [h, h2] at h1
      exact hpi i hi j hj h1.symm
    have hf1 : m778_f P 1 = n := by
      have h8 : m778_f P 0 = n := by
        rw [← hcard, m778_vst_card subset_rfl (m778_self_face (m778_nonempty_of_dim
          (show dim778 P = 1 + 1 by omega)))]
      rw [← m778_euler2 hP, h8]
    have heq : ((Finset.range n).image fun i => m778_gen P ({vrt i, vrt ((i + 1) % n)} :
        Finset (Pt778 a))) = faces778 P 1 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      unfold m778_f at hf1
      omega
    rw [← heq] at hE
    obtain ⟨i, hi, hgen⟩ := Finset.mem_image.1 hE
    refine ⟨i, Finset.mem_range.1 hi, ?_⟩
    rw [← hgen]
    exact (m778_adj_gen hP (hadj i (Finset.mem_range.1 hi))).2
  refine m778_poly_iso hP (m778_para_dim hn) φ ?_ ?_ ?_ ?_
  · intro x hx y hy h
    rw [hvv] at hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hi hj
    rw [hφ i hi, hφ j hj] at h
    rw [hvi i hi j hj (by rw [m778_pp_inj h])]
  · rw [hvv, m778_para_vst, Finset.image_image, m778_para]
    apply Finset.image_congr
    intro i hi
    exact hφ i (Finset.mem_range.1 hi)
  · intro E hE
    obtain ⟨i, hi, hvE⟩ := hall E hE
    refine ⟨{m778_pp i, m778_pp ((i + 1) % n)}, ?_, ?_⟩
    · rw [m778_para_edges hn]
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    · rw [hvE, himage i hi, hpara]
      exact hpairp i hi
  · intro F hF
    rw [m778_para_edges hn] at hF
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
    rw [Finset.mem_range] at hi
    obtain ⟨E, hE, hvE⟩ := hadj i hi
    refine ⟨E, hE, ?_⟩
    rw [hvE, himage i hi, hpara]
    exact hpairp i hi

open Classical in
/-- A set of vertices closed under neighbours and missing at most two vertices is everything. -/
theorem m778_small_outside {a : ℕ} {P : Finset (Pt778 a)} (hP : dim778 P = 2) {C : Finset (Pt778 a)}
    (hC : C ⊆ m778_vst P P) (hclosed : ∀ v ∈ C, ∀ w, m778_adj778 P v w → w ∈ C)
    (hsmall : (m778_vst P P).card ≤ C.card + 2) : m778_vst P P = C := by
  by_contra hne
  obtain ⟨u, hu, huC⟩ : ∃ u ∈ m778_vst P P, u ∉ C := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm (fun x hx => h x hx) hC)
  have h1 : ((m778_vst P P).filter fun w => m778_adj778 P u w) ⊆ ((m778_vst P P) \ C).erase u := by
    intro w hw
    obtain ⟨hwV, hadj⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_erase.2 ⟨fun h => (m778_adj_ne hadj) h.symm, Finset.mem_sdiff.2 ⟨hwV, ?_⟩⟩
    intro hwC
    exact huC (hclosed w hwC u (m778_adj_symm hadj))
  have h2 := Finset.card_le_card h1
  rw [m778_nbrs_card hP hu] at h2
  have h3 : ((m778_vst P P) \ C).card = (m778_vst P P).card - C.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hC]
  have h4 : (((m778_vst P P) \ C).erase u).card = ((m778_vst P P) \ C).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hu, huC⟩)
  have h5 : C.card ≤ (m778_vst P P).card := Finset.card_le_card hC
  omega

open Classical in
/-- A polygon with at most five vertices has the lattice of a standard polygon. -/
theorem m778_polygon_same {a : ℕ} {P : Finset (Pt778 a)} (hP : dim778 P = 2) (hle : m778_f P 0 ≤ 5) :
    same778 P (m778_para (m778_f P 0)) := by
  classical
  have hPne : P.Nonempty := m778_nonempty_of_dim (show dim778 P = 1 + 1 by omega)
  have h3 : 3 ≤ m778_f P 0 := m778_polygon_three hP
  have hcard : (m778_vst P P).card = m778_f P 0 := m778_vst_card subset_rfl (m778_self_face hPne)
  obtain ⟨v0, hv0⟩ : (m778_vst P P).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v1, ha01⟩ := m778_some_nbr hP hv0
  have hv1 : v1 ∈ m778_vst P P := m778_adj_mem ha01
  obtain ⟨v2, ha12, hne20⟩ := m778_other_nbr hP hv1 (m778_adj_symm ha01)
  have hv2 : v2 ∈ m778_vst P P := m778_adj_mem ha12
  obtain ⟨v3, ha23, hne31⟩ := m778_other_nbr hP hv2 (m778_adj_symm ha12)
  have hv3 : v3 ∈ m778_vst P P := m778_adj_mem ha23
  obtain ⟨v4, ha34, hne42⟩ := m778_other_nbr hP hv3 (m778_adj_symm ha23)
  have hv4 : v4 ∈ m778_vst P P := m778_adj_mem ha34
  have h01 : v0 ≠ v1 := m778_adj_ne ha01
  have h12 : v1 ≠ v2 := m778_adj_ne ha12
  have h23 : v2 ≠ v3 := m778_adj_ne ha23
  have h34 : v3 ≠ v4 := m778_adj_ne ha34
  have h02 : v0 ≠ v2 := fun h => hne20 h.symm
  have h13 : v1 ≠ v3 := fun h => hne31 h.symm
  have h24 : v2 ≠ v4 := fun h => hne42 h.symm
  have hmem : ∀ {v w : Pt778 a}, m778_adj778 P v w → w ∈ (m778_vst P P).filter fun x => m778_adj778 P v x :=
    fun h => Finset.mem_filter.2 ⟨m778_adj_mem h, h⟩
  have hn1 : ((m778_vst P P).filter fun x => m778_adj778 P v1 x) = {v0, v2} :=
    m778_nbrs_eq hP hv1 (m778_adj_symm ha01) ha12 h02
  have hn2 : ((m778_vst P P).filter fun x => m778_adj778 P v2 x) = {v1, v3} :=
    m778_nbrs_eq hP hv2 (m778_adj_symm ha12) ha23 h13
  have hn3 : ((m778_vst P P).filter fun x => m778_adj778 P v3 x) = {v2, v4} :=
    m778_nbrs_eq hP hv3 (m778_adj_symm ha23) ha34 h24
  -- the walk does not return to the start after three steps
  have h03 : m778_f P 0 = 3 → v3 = v0 := by
    intro hn
    by_contra hcon
    have hsub : ({v0, v1, v2, v3} : Finset (Pt778 a)) ⊆ m778_vst P P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc : ({v0, v1, v2, v3} : Finset (Pt778 a)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, show v0 ≠ v3 from fun h => hcon h.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega
  have hclosed3 : v3 = v0 → ∀ v ∈ ({v0, v1, v2} : Finset (Pt778 a)), ∀ w, m778_adj778 P v w →
      w ∈ ({v0, v1, v2} : Finset (Pt778 a)) := by
    intro hv30 v hv w hw
    have hn0 : ((m778_vst P P).filter fun x => m778_adj778 P v0 x) = {v1, v2} :=
      m778_nbrs_eq hP hv0 ha01 (by rw [← hv30]; exact m778_adj_symm ha23) h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have := hmem hw
      rw [hn0] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp
    · have := hmem hw
      rw [hn1] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp
    · have := hmem hw
      rw [hn2, hv30] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp
  have hc3 : ({v0, v1, v2} : Finset (Pt778 a)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hsub3 : ({v0, v1, v2} : Finset (Pt778 a)) ⊆ m778_vst P P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hne30 : 4 ≤ m778_f P 0 → v3 ≠ v0 := by
    intro hn hv30
    have := m778_small_outside hP hsub3 (hclosed3 hv30) (by omega)
    rw [this, hc3] at hcard
    omega
  set vrt : ℕ → Pt778 a := fun i =>
    match i with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | _ => v4 with hvrt
  rcases (show m778_f P 0 = 3 ∨ m778_f P 0 = 4 ∨ m778_f P 0 = 5 by omega) with hn | hn | hn
  · -- a triangle
    have hv30 : v3 = v0 := h03 hn
    have ha20 : m778_adj778 P v2 v0 := by rw [← hv30]; exact ha23
    have hV : m778_vst P P = {v0, v1, v2} := (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    rw [hn]
    refine m778_cycle_iso (by omega) hP vrt (by omega) ?_ ?_
    · rw [hV]
      have hr : Finset.range 3 = {0, 1, 2} := by decide
      rw [hr]
      simp [hvrt]
    · intro i hi
      interval_cases i
      · exact ha01
      · exact ha12
      · exact ha20
  · -- a quadrilateral
    have hv30 : v3 ≠ v0 := hne30 (by omega)
    have hc4 : ({v0, v1, v2, v3} : Finset (Pt778 a)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, show v0 ≠ v3 from fun h => hv30 h.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hsub4 : ({v0, v1, v2, v3} : Finset (Pt778 a)) ⊆ m778_vst P P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hV : m778_vst P P = {v0, v1, v2, v3} := (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
    have h41 : v4 ≠ v1 := by
      intro h
      have := hmem (m778_adj_symm (h ▸ ha34))
      rw [hn1] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hv30 h'
      · exact h23 h'.symm
    have ha30 : m778_adj778 P v3 v0 := by
      have h1 : v4 ∈ m778_vst P P := hv4
      rw [hV] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact ha34
      · exact absurd rfl h41
      · exact absurd rfl h24
      · exact absurd rfl h34
    rw [hn]
    refine m778_cycle_iso (by omega) hP vrt (by omega) ?_ ?_
    · rw [hV]
      have hr : Finset.range 4 = {0, 1, 2, 3} := by decide
      rw [hr]
      simp [hvrt]
    · intro i hi
      interval_cases i
      · exact ha01
      · exact ha12
      · exact ha23
      · exact ha30
  · -- a pentagon
    have hv30 : v3 ≠ v0 := hne30 (by omega)
    have h41 : v4 ≠ v1 := by
      intro h
      have := hmem (m778_adj_symm (h ▸ ha34))
      rw [hn1] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hv30 h'
      · exact h23 h'.symm
    have h40 : v4 ≠ v0 := by
      intro hv40
      have hn0 : ((m778_vst P P).filter fun x => m778_adj778 P v0 x) = {v1, v3} :=
        m778_nbrs_eq hP hv0 ha01 (by rw [← hv40]; exact m778_adj_symm ha34) h13
      have hclosed4 : ∀ v ∈ ({v0, v1, v2, v3} : Finset (Pt778 a)), ∀ w, m778_adj778 P v w →
          w ∈ ({v0, v1, v2, v3} : Finset (Pt778 a)) := by
        intro v hv w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · have := hmem hw
          rw [hn0] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
        · have := hmem hw
          rw [hn1] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
        · have := hmem hw
          rw [hn2] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
        · have := hmem hw
          rw [hn3, hv40] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
      have hc4 : ({v0, v1, v2, v3} : Finset (Pt778 a)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, show v0 ≠ v3 from fun h => hv30 h.symm]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hsub4 : ({v0, v1, v2, v3} : Finset (Pt778 a)) ⊆ m778_vst P P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have := m778_small_outside hP hsub4 hclosed4 (by omega)
      rw [this, hc4] at hcard
      omega
    have hc5 : ({v0, v1, v2, v3, v4} : Finset (Pt778 a)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, show v0 ≠ v3 from fun h => hv30 h.symm,
          show v0 ≠ v4 from fun h => h40 h.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, show v1 ≠ v4 from fun h => h41 h.symm]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    have hsub5 : ({v0, v1, v2, v3, v4} : Finset (Pt778 a)) ⊆ m778_vst P P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hV : m778_vst P P = {v0, v1, v2, v3, v4} :=
      (Finset.eq_of_subset_of_card_le hsub5 (by omega)).symm
    obtain ⟨v5, ha45, hne53⟩ := m778_other_nbr hP hv4 (m778_adj_symm ha34)
    have ha40 : m778_adj778 P v4 v0 := by
      have h1 : v5 ∈ m778_vst P P := m778_adj_mem ha45
      rw [hV] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact ha45
      · exfalso
        have := hmem (m778_adj_symm ha45)
        rw [hn1] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact h40 h'
        · exact h24 h'.symm
      · exfalso
        have := hmem (m778_adj_symm ha45)
        rw [hn2] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact h41 h'
        · exact h34 h'.symm
      · exact absurd rfl hne53
      · exact absurd rfl (m778_adj_ne ha45)
    rw [hn]
    refine m778_cycle_iso (by omega) hP vrt (by omega) ?_ ?_
    · rw [hV]
      have hr : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
      rw [hr]
      simp [hvrt]
    · intro i hi
      interval_cases i
      · exact ha01
      · exact ha12
      · exact ha23
      · exact ha34
      · exact ha40

/-- Three dimensions force a polygon from a finite list. -/
theorem m778_pos_three : listBound778 2 3 := by
  classical
  refine ⟨{m778_para 3, m778_para 4, m778_para 5}, ?_, ?_⟩
  · intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact ⟨Finset.card_pos.1 (by rw [m778_para_card]; omega), m778_para_dim (by omega)⟩
    · exact ⟨Finset.card_pos.1 (by rw [m778_para_card]; omega), m778_para_dim (by omega)⟩
    · exact ⟨Finset.card_pos.1 (by rw [m778_para_card]; omega), m778_para_dim (by omega)⟩
  · intro d hd S hSne hSd
    obtain ⟨F, hF⟩ := m778_exists_dim_face d S hSne hSd 3 hd
    obtain ⟨hFS, hFsup, hFd⟩ := m778_mem_faces.1 hF
    obtain ⟨T, hT, h3, h5⟩ := m778_small_face_gen hFd
    obtain ⟨hTF, hTsup, hTd⟩ := m778_mem_faces.1 hT
    refine ⟨T, m778_mem_faces.2 ⟨hTF.trans hFS, m778_face_trans hTF hFsup hTsup, hTd⟩,
      m778_para (m778_f T 0), ?_, m778_polygon_same hTd h5⟩
    have h6 : m778_f T 0 = 3 ∨ m778_f T 0 = 4 ∨ m778_f T 0 = 5 := by omega
    rcases h6 with h6 | h6 | h6 <;> rw [h6] <;> simp

theorem wishpool_solution : wishpool_target_prop := ⟨m778_pos_three, m778_not_two⟩
