/-
Copyright 2026 Hong Haomiao (洪浩淼).
Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Counterexample to Kourovka Notebook Problem 20.76 (Pyber's Abelian Subgroup Order Conjecture)

Formalized by **Gemini Neon** based on Proposition 6.1 of:
* K. Muliarchyk, *Abelian subgroups of finite 2-groups: counterexamples to Problems 20.75 and 20.76*,
  September 2026.

*Source problem:* `FormalConjectures/Kourovka/20_76.lean` in `google-deepmind/formal-conjectures`
(E. I. Khukhro & V. D. Mazurov, eds., *The Kourovka Notebook*, Problem 20.76, by L. Pyber).
-/

@[expose] public section

noncomputable section

namespace Kourovka.«20.76»

private abbrev F2 := ZMod 2
private abbrev U := Fin 59 → F2
private abbrev W0 := Fin 13 → F2
private abbrev Pair59 := { p : Fin 59 × Fin 59 // p.1 < p.2 }
private abbrev Coeff := Fin 13 → Pair59 → F2

private local instance (priority := high) : Fintype U := Fintype.ofFinite U
private local instance (priority := high) : Fintype W0 := Fintype.ofFinite W0
private local instance (priority := high) : Fintype Pair59 := Fintype.ofFinite Pair59
private local instance (priority := high) : Fintype Coeff := Fintype.ofFinite Coeff
private local instance (priority := high) (n : ℕ) : Fintype (Fin n → U) :=
  Fintype.ofFinite (Fin n → U)

private lemma card_U : Fintype.card U = 2 ^ 59 := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, show Fintype.card F2 = 2 from rfl]

private lemma card_W0 : Fintype.card W0 = 2 ^ 13 := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, show Fintype.card F2 = 2 from rfl]

private lemma f2_eq_zero_or_one (r : F2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Part 1: Bilinear and alternating forms over `F2` -/

private def formA (c : Coeff) (u v : U) : W0 :=
  fun h => ∑ p : Pair59, c h p * (u p.1.1 * v p.1.2)

private def formS (c : Coeff) (u v : U) : W0 :=
  formA c u v + formA c v u

private lemma f2_add_self (x : F2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma f2_eq_of_add_eq_zero {x y : F2} (h : x + y = 0) : x = y := by
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

private lemma u_add_self (u : U) : u + u = 0 := by
  ext i; exact f2_add_self (u i)

private lemma w0_add_self (z : W0) : z + z = 0 := by
  ext h; exact f2_add_self (z h)

private lemma formA_zero_left (c : Coeff) (v : U) : formA c 0 v = 0 := by
  ext h; simp [formA]

private lemma formA_zero_right (c : Coeff) (u : U) : formA c u 0 = 0 := by
  ext h; simp [formA]

private lemma formA_add_left (c : Coeff) (u₁ u₂ v : U) :
    formA c (u₁ + u₂) v = formA c u₁ v + formA c u₂ v := by
  ext h
  simp only [formA, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private lemma formA_add_right (c : Coeff) (u v₁ v₂ : U) :
    formA c u (v₁ + v₂) = formA c u v₁ + formA c u v₂ := by
  ext h
  simp only [formA, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private def IsCommonIsotropic (c : Coeff) (X : Submodule F2 U) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, formS c u v = 0

/-! ### Part 2: Counting argument for 13 alternating forms with no 9-dim common isotropic subspace -/

/-- Every `d`-dimensional subspace `X` of `Fin 59 → F2` has a pivot set `I` of size `d`
such that the coordinate projection `X → (I → F2)` is a linear equivalence. -/
private lemma exists_pivot_equiv {d : ℕ} (X : Submodule F2 U) (hX : Module.finrank F2 X = d) :
    ∃ (I : Finset (Fin 59)), I.card = d ∧
      ∃ (e : I → X), ∀ (i j : I), (e i : U) j.1 = if j = i then 1 else 0 := by
  classical
  have hfin : Module.finrank F2 (Fin d → F2) = d := by simp
  let b : Module.Basis (Fin d) F2 X := Module.finBasisOfFinrankEq F2 X hX
  let col : Fin 59 → (Fin d → F2) := fun j a => (b a : U) j
  have hspan : Submodule.span F2 (Set.range col) = ⊤ := by
    by_contra hne
    let φ : (Fin d → F2) →ₗ[F2] U :=
      { toFun := fun v j => ∑ a : Fin d, v a * col j a
        map_add' := fun v w => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by ext j; simp [mul_assoc, Finset.mul_sum] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsum : (∑ a : Fin d, v a • (b a : U)) = 0 := by
        ext j
        have hj := congrFun hv j
        simpa [φ, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hsumX : (∑ a : Fin d, v a • b a) = 0 := Subtype.ext (by simpa using hsum)
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent v hsumX
      ext a; exact hlin a
    obtain ⟨f, hf_ne, hf_zero⟩ : ∃ f : (Fin d → F2) →ₗ[F2] F2, f ≠ 0 ∧
        ∀ x ∈ Submodule.span F2 (Set.range col), f x = 0 := by
      let S := Submodule.span F2 (Set.range col)
      obtain ⟨g, hg⟩ := Submodule.exists_isCompl S
      have hg_nt : Nontrivial g := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        have hg_bot : g = ⊥ := Submodule.eq_bot_of_subsingleton
        have hS_top : S = ⊤ := by
          have := hg.sup_eq_top
          rw [hg_bot, sup_bot_eq] at this
          exact this
        exact hne hS_top
      obtain ⟨y, hy_ne⟩ := exists_ne (0 : g)
      let bg := Module.Basis.ofVectorSpace F2 g
      have hbg_ne : Nonempty (Module.Basis.ofVectorSpaceIndex F2 g) := by
        by_contra h
        rw [not_nonempty_iff] at h
        have : Subsingleton g := bg.equivFun.subsingleton
        exact hy_ne (Subsingleton.elim y 0)
      let i0 := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex F2 g)
      let eSg := S.prodEquivOfIsCompl g hg
      let proj_g : (Fin d → F2) →ₗ[F2] g := (LinearMap.snd F2 S g).comp eSg.symm.toLinearMap
      let f : (Fin d → F2) →ₗ[F2] F2 := (bg.coord i0).comp proj_g
      refine ⟨f, ?_, ?_⟩
      · intro hf0
        have hpair : eSg (0, bg i0) = (bg i0 : Fin d → F2) := by
          show (0 : Fin d → F2) + (bg i0 : Fin d → F2) = (bg i0 : Fin d → F2)
          exact zero_add _
        have hsymm : eSg.symm (bg i0 : Fin d → F2) = (0, bg i0) := by
          conv_lhs => rw [← hpair]
          exact eSg.symm_apply_apply (0, bg i0)
        have h1 : f (bg i0 : Fin d → F2) = 1 := by
          simp [f, proj_g, hsymm]
        rw [hf0] at h1
        simp at h1
      · intro x hx
        have hpair : eSg (⟨x, hx⟩, 0) = x := by
          show x + 0 = x
          exact add_zero x
        have hsymm : eSg.symm x = (⟨x, hx⟩, 0) := by
          conv_lhs => rw [← hpair]
          exact eSg.symm_apply_apply (⟨x, hx⟩, 0)
        simp [f, proj_g, hsymm]
    let v : Fin d → F2 := fun a => f (Pi.single a 1)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hf_ne
      ext a
      have ha := congrFun hv0 a
      simpa [v] using ha
    have hφv : φ v = 0 := by
      ext j
      have hcol_mem : col j ∈ Submodule.span F2 (Set.range col) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hfj := hf_zero (col j) hcol_mem
      have hdecomp : col j = ∑ a : Fin d, col j a • Pi.single a (1 : F2) := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hfj
      simp only [map_smul, smul_eq_mul] at hfj
      simpa [φ, v, mul_comm] using hfj
    exact hv_ne (hφ_inj (hφv.trans (map_zero φ).symm))
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ :=
    exists_linearIndependent F2 (Set.range col)
  have hs_span_top : Submodule.span F2 s = ⊤ := hs_span.trans hspan
  have hpre : ∀ x : s, ∃ j : Fin 59, col j = x.1 := fun x => hs_sub x.2
  choose idx hidx using hpre
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let I : Finset (Fin 59) := Finset.univ.image idx
  have hcard_s : Fintype.card s = d := by
    let bs := Module.Basis.mk hs_lin (by rw [Subtype.range_coe, hs_span_top])
    have := Module.finrank_eq_card_basis bs
    rw [hfin] at this
    exact this.symm
  have hI_card : I.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_s]
  let πI : X →ₗ[F2] (I → F2) :=
    { toFun := fun x i => (x : U) i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπI_inj : Function.Injective πI := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let v : Fin d → F2 := b.repr x
    have hv_col : ∀ y ∈ s, ∑ a : Fin d, v a * y a = 0 := by
      intro y hy
      have hi_mem : idx ⟨y, hy⟩ ∈ I := Finset.mem_image_of_mem idx (Finset.mem_univ _)
      have h0 := congrFun hx ⟨idx ⟨y, hy⟩, hi_mem⟩
      have hx_eq : x = ∑ a : Fin d, v a • b a := (b.sum_repr x).symm
      have hx_val : (x : U) (idx ⟨y, hy⟩) = ∑ a : Fin d, v a * col (idx ⟨y, hy⟩) a := by
        conv_lhs => rw [hx_eq]
        simp [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hidx ⟨y, hy⟩] at hx_val
      simpa [πI, hx_val] using h0
    have hv_all : ∀ y : Fin d → F2, ∑ a : Fin d, v a * y a = 0 := by
      intro y
      have hy : y ∈ Submodule.span F2 s := by rw [hs_span_top]; trivial
      refine Submodule.span_induction (p := fun y _ => ∑ a : Fin d, v a * y a = 0)
        (fun y hy => hv_col y hy) (by simp)
        (fun y₁ y₂ _ _ h1 h2 => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero])
        (fun r y _ hy => by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ a : Fin d, v a * (r * y a) = r * ∑ a : Fin d, v a * y a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [this, hy, mul_zero]) hy
    have hv0 : v = 0 := by
      ext a
      have ha := hv_all (Pi.single a 1)
      simpa [Pi.single_apply] using ha
    exact b.repr.injective (by simpa [v] using hv0)
  have hπI_bij : Function.Bijective πI := by
    have hcard_eq : Fintype.card X = Fintype.card (I → F2) := by
      have h1 : Fintype.card X = Fintype.card F2 ^ d := by
        rw [← hX]; exact Module.card_eq_pow_finrank (K := F2) (V := X)
      have h2 : Fintype.card (I → F2) = Fintype.card F2 ^ d := by
        simp [Fintype.card_pi, hI_card]
      rw [h1, h2]
    exact (Fintype.bijective_iff_injective_and_card πI).mpr ⟨hπI_inj, hcard_eq⟩
  let eI : X ≃ₗ[F2] (I → F2) := LinearEquiv.ofBijective πI hπI_bij
  refine ⟨I, hI_card, fun i => eI.symm (Pi.single i 1), fun i j => ?_⟩
  have h := congrFun (eI.apply_symm_apply (Pi.single i 1)) j
  change (eI (eI.symm (Pi.single i 1))) j = if j = i then 1 else 0
  rw [h, Pi.single_apply]

private lemma card_pivPairs (I : Finset (Fin 59)) (hI : I.card = 9) :
    (Finset.univ.filter fun p : Pair59 => p.1.1 ∈ I ∧ p.1.2 ∈ I).card = 36 := by
  classical
  let f : Pair59 → Finset (Fin 59) := fun p => {p.1.1, p.1.2}
  have hf_inj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have h1 : p.1.1 ∈ f q := by rw [← hpq]; simp [f]
    have h2 : p.1.2 ∈ f q := by rw [← hpq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hp := p.2
    have hq := q.2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
    · exact Prod.ext h1 h2
    · exact absurd (lt_trans hp (h2.symm ▸ hq)) (by rw [h1]; exact lt_irrefl _)
    · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
  have himg : (Finset.univ.filter fun p : Pair59 => p.1.1 ∈ I ∧ p.1.2 ∈ I).image f =
      I.powersetCard 2 := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, Finset.card_pair (ne_of_lt p.2)⟩
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rintro ⟨hsI, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha : a ∈ I := hsI (by simp)
      have hb : b ∈ I := hsI (by simp)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, ⟨ha, hb⟩, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, ⟨hb, ha⟩, by simp [f, Finset.pair_comm]⟩
  rw [← Finset.card_image_of_injective _ hf_inj, himg, Finset.card_powersetCard, hI]
  decide

open Classical in
/-- For any fixed 9-dimensional subspace `X ⊆ U`, at most `2 ^ (13 * (|Pair59| - 36))`
coefficient arrays make `X` common-isotropic. -/
private lemma card_commonIsotropic_le (X : Submodule F2 U) (hX : Module.finrank F2 X = 9) :
    (Finset.univ.filter fun c : Coeff => IsCommonIsotropic c X).card ≤
      2 ^ (13 * (Fintype.card Pair59 - 36)) := by
  obtain ⟨I, hI, e, he⟩ := exists_pivot_equiv X hX
  let piv : Finset Pair59 := Finset.univ.filter fun p => p.1.1 ∈ I ∧ p.1.2 ∈ I
  have hpiv_card : piv.card = 36 := card_pivPairs I hI
  let nonPiv := { q : Pair59 // q ∉ piv }
  have hnonPiv_card : Fintype.card nonPiv = Fintype.card Pair59 - 36 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hpiv_card]
  let rest : { c : Coeff // IsCommonIsotropic c X } → (Fin 13 → nonPiv → F2) :=
    fun c h q => c.1 h q.1
  have hrest_inj : Function.Injective rest := by
    intro c₁ c₂ hEq
    apply Subtype.ext
    funext h p
    by_cases hp : p ∈ piv
    · have hp12 : p.1.1 ∈ I ∧ p.1.2 ∈ I := (Finset.mem_filter.mp hp).2
      have hp1 : p.1.1 ∈ I := hp12.1
      have hp2 : p.1.2 ∈ I := hp12.2
      let u : U := (e ⟨p.1.1, hp1⟩ : U)
      let v : U := (e ⟨p.1.2, hp2⟩ : U)
      have huX : u ∈ X := (e ⟨p.1.1, hp1⟩).2
      have hvX : v ∈ X := (e ⟨p.1.2, hp2⟩).2
      have hS1 : formS c₁.1 u v h = 0 := congrFun (c₁.2 u huX v hvX) h
      have hS2 : formS c₂.1 u v h = 0 := congrFun (c₂.2 u huX v hvX) h
      have hterm : ∀ (c : Coeff),
          formS c u v h = c h p + ∑ q ∈ pivᶜ, c h q * (u q.1.1 * v q.1.2 + u q.1.2 * v q.1.1) := by
        intro c
        have hsum : formS c u v h =
            ∑ q : Pair59, c h q * (u q.1.1 * v q.1.2 + u q.1.2 * v q.1.1) := by
          simp only [formS, formA, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
        rw [hsum, ← Finset.sum_add_sum_compl piv]
        congr 1
        rw [Finset.sum_eq_single p]
        · have hu1 : u p.1.1 = 1 := by simpa [u] using he ⟨p.1.1, hp1⟩ ⟨p.1.1, hp1⟩
          have hv2 : v p.1.2 = 1 := by simpa [v] using he ⟨p.1.2, hp2⟩ ⟨p.1.2, hp2⟩
          have hu2 : u p.1.2 = 0 := by
            have hne : (⟨p.1.2, hp2⟩ : I) ≠ ⟨p.1.1, hp1⟩ := by
              intro heq; exact ne_of_gt p.2 (congrArg Subtype.val heq)
            simpa [u, hne] using he ⟨p.1.1, hp1⟩ ⟨p.1.2, hp2⟩
          rw [hu1, hv2, hu2]; ring
        · intro q hq hqp
          have hq12 : q.1.1 ∈ I ∧ q.1.2 ∈ I := (Finset.mem_filter.mp hq).2
          have hq1 : q.1.1 ∈ I := hq12.1
          have hq2 : q.1.2 ∈ I := hq12.2
          have h1 : u q.1.1 * v q.1.2 = 0 := by
            by_cases h11 : q.1.1 = p.1.1
            · have h22 : q.1.2 ≠ p.1.2 := fun h22 => hqp (Subtype.ext (Prod.ext h11 h22))
              have hne : (⟨q.1.2, hq2⟩ : I) ≠ ⟨p.1.2, hp2⟩ := fun heq =>
                h22 (congrArg Subtype.val heq)
              have hvq : v q.1.2 = 0 := by simpa [v, hne] using he ⟨p.1.2, hp2⟩ ⟨q.1.2, hq2⟩
              rw [hvq, mul_zero]
            · have hne : (⟨q.1.1, hq1⟩ : I) ≠ ⟨p.1.1, hp1⟩ := fun heq =>
                h11 (congrArg Subtype.val heq)
              have huq : u q.1.1 = 0 := by simpa [u, hne] using he ⟨p.1.1, hp1⟩ ⟨q.1.1, hq1⟩
              rw [huq, zero_mul]
          have h2 : u q.1.2 * v q.1.1 = 0 := by
            by_cases h21 : q.1.2 = p.1.1
            · have h12 : q.1.1 ≠ p.1.2 := fun h12 => by
                have := lt_trans q.2 (h21 ▸ p.2)
                rw [h12] at this
                exact lt_irrefl _ this
              have hne : (⟨q.1.1, hq1⟩ : I) ≠ ⟨p.1.2, hp2⟩ := fun heq =>
                h12 (congrArg Subtype.val heq)
              have hvq : v q.1.1 = 0 := by simpa [v, hne] using he ⟨p.1.2, hp2⟩ ⟨q.1.1, hq1⟩
              rw [hvq, mul_zero]
            · have hne : (⟨q.1.2, hq2⟩ : I) ≠ ⟨p.1.1, hp1⟩ := fun heq =>
                h21 (congrArg Subtype.val heq)
              have huq : u q.1.2 = 0 := by simpa [u, hne] using he ⟨p.1.1, hp1⟩ ⟨q.1.2, hq2⟩
              rw [huq, zero_mul]
          rw [h1, h2, add_zero, mul_zero]
        · intro hnot; exact absurd hp hnot
      rw [hterm c₁.1] at hS1
      rw [hterm c₂.1] at hS2
      have hsum_eq :
          ∑ q ∈ pivᶜ, c₁.1 h q * (u q.1.1 * v q.1.2 + u q.1.2 * v q.1.1) =
          ∑ q ∈ pivᶜ, c₂.1 h q * (u q.1.1 * v q.1.2 + u q.1.2 * v q.1.1) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : q ∉ piv := Finset.mem_compl.mp hq
        have hc := congrFun (congrFun hEq h) ⟨q, hq'⟩
        simp only [rest] at hc
        rw [hc]
      rw [hsum_eq] at hS1
      exact (f2_eq_of_add_eq_zero hS1).trans (f2_eq_of_add_eq_zero hS2).symm
    · have hc := congrFun (congrFun hEq h) ⟨p, hp⟩
      simpa [rest] using hc
  calc (Finset.univ.filter fun c : Coeff => IsCommonIsotropic c X).card
      = Fintype.card { c : Coeff // IsCommonIsotropic c X } := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Fin 13 → nonPiv → F2) := Fintype.card_le_of_injective rest hrest_inj
    _ = 2 ^ (13 * (Fintype.card Pair59 - 36)) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hnonPiv_card,
          show Fintype.card F2 = 2 from rfl, ← pow_mul, mul_comm]

open Classical in
/-- A 9-dimensional `F2`-subspace `X` has at least `(2 ^ 8) ^ m` linearly independent `m`-tuples
for every `m ≤ 9`. -/
private lemma card_linIndep_ge (X : Submodule F2 U) (hX : Module.finrank F2 X = 9) :
    ∀ m ≤ 9, (2 ^ 8) ^ m ≤
      (Finset.univ.filter fun f : Fin m → U => (∀ i, f i ∈ X) ∧ LinearIndependent F2 f).card := by
  intro m hm
  induction m with
  | zero =>
    have hmem : (Fin.elim0 : Fin 0 → U) ∈
        Finset.univ.filter (fun f : Fin 0 → U => (∀ i, f i ∈ X) ∧ LinearIndependent F2 f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
    have hpos : 0 < (Finset.univ.filter fun f : Fin 0 → U =>
        (∀ i, f i ∈ X) ∧ LinearIndependent F2 f).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ m ih =>
    have hm9 : m ≤ 9 := Nat.le_of_succ_le hm
    have ih' := ih hm9
    let S_m := Finset.univ.filter fun f : Fin m → U => (∀ i, f i ∈ X) ∧ LinearIndependent F2 f
    let S_succ := Finset.univ.filter fun g : Fin (m + 1) → U =>
      (∀ i, g i ∈ X) ∧ LinearIndependent F2 g
    let extOf (f : Fin m → U) : Finset (Fin (m + 1) → U) :=
      (Finset.univ.filter fun v : U => v ∈ X ∧ v ∉ Submodule.span F2 (Set.range f)).image
        (fun v => Fin.snoc (α := fun _ => U) f v)
    have hdisj : Set.PairwiseDisjoint (S_m : Set (Fin m → U)) extOf := by
      intro f₁ _ f₂ _ hne
      change Disjoint (extOf f₁) (extOf f₂)
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hg₁
      obtain ⟨v₂, _, hEq⟩ := Finset.mem_image.mp hg₂
      apply hne
      funext i
      have hi := congrFun hEq i.castSucc
      simpa [Fin.snoc_castSucc] using hi.symm
    have hsub : S_m.biUnion extOf ⊆ S_succ := by
      intro g hg
      obtain ⟨f, hf, hgf⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨hfX, hflin⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hgf
      obtain ⟨hvX, hvspan⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hvX
        · simpa using hfX j
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : (∑ j : Fin m, c j.castSucc • f j) + c (Fin.last m) • v = 0 := by
          simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hc
        have hlast : c (Fin.last m) = 0 := by
          by_contra hne0
          have hmem : c (Fin.last m) • v ∈ Submodule.span F2 (Set.range f) := by
            have heq : c (Fin.last m) • v = -(∑ j : Fin m, c j.castSucc • f j) :=
              eq_neg_of_add_eq_zero_right hsum
            rw [heq]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          have hv_mem : v ∈ Submodule.span F2 (Set.range f) := by
            have := Submodule.smul_mem _ (c (Fin.last m))⁻¹ hmem
            simpa [smul_smul, inv_mul_cancel₀ hne0] using this
          exact hvspan hv_mem
        rw [hlast, zero_smul, add_zero] at hsum
        have hcast : ∀ j : Fin m, c j.castSucc = 0 :=
          Fintype.linearIndependent_iff.mp hflin (fun j => c j.castSucc) hsum
        intro i
        exact Fin.lastCases hlast hcast i
    have hcard_ext : ∀ f ∈ S_m, 2 ^ 8 ≤ (extOf f).card := by
      intro f hf
      obtain ⟨hfX, hflin⟩ := (Finset.mem_filter.mp hf).2
      have hsnoc_inj : Function.Injective (fun v : U => Fin.snoc (α := fun _ => U) f v) := by
        intro v₁ v₂ hEq
        have hlast := congrFun hEq (Fin.last m)
        simpa using hlast
      rw [Finset.card_image_of_injective _ hsnoc_inj]
      let A : Finset U := Finset.univ.filter (fun v => v ∈ X)
      let B : Finset U := Finset.univ.filter (fun v => v ∈ Submodule.span F2 (Set.range f))
      have hBA : B ⊆ A := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle : Submodule.span F2 (Set.range f) ≤ X :=
          Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfX i)
        exact hle hv.2
      have hdiff : Finset.univ.filter (fun v : U => v ∈ X ∧ v ∉ Submodule.span F2 (Set.range f)) =
          A \ B := by
        ext v; simp [A, B]
      rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]
      have hA_card : A.card = 2 ^ 9 := by
        have h1 : A.card = Fintype.card X := by
          rw [← Fintype.card_subtype]
        rw [h1, Module.card_eq_pow_finrank (K := F2) (V := X), hX]
        rfl
      have hB_card : B.card = 2 ^ m := by
        have h1 : B.card = Fintype.card (Submodule.span F2 (Set.range f)) := by
          rw [← Fintype.card_subtype]
        rw [h1, Module.card_eq_pow_finrank (K := F2) (V := Submodule.span F2 (Set.range f)),
          finrank_span_eq_card hflin, Fintype.card_fin]
        rfl
      rw [hA_card, hB_card]
      have hm8 : m ≤ 8 := by omega
      have hpow : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hm8
      omega
    calc (2 ^ 8) ^ (m + 1)
        = (2 ^ 8) ^ m * 2 ^ 8 := by rw [pow_succ]
      _ ≤ S_m.card * 2 ^ 8 := Nat.mul_le_mul_right _ ih'
      _ = ∑ _f ∈ S_m, 2 ^ 8 := by simp
      _ ≤ ∑ f ∈ S_m, (extOf f).card := Finset.sum_le_sum hcard_ext
      _ = (S_m.biUnion extOf).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S_succ.card := Finset.card_le_card hsub

open Classical in
/-- There exists a 13-tuple of alternating bilinear forms on `F2^59` with no common 9-dimensional
isotropic subspace. -/
private lemma exists_good_coeff :
    ∃ c : Coeff, ∀ X : Submodule F2 U, Module.finrank F2 X = 9 → ¬ IsCommonIsotropic c X := by
  let Sub9 : Finset (Submodule F2 U) := Finset.univ.filter fun X => Module.finrank F2 X = 9
  let Bases (X : Submodule F2 U) : Finset (Fin 9 → U) :=
    Finset.univ.filter fun f => (∀ i, f i ∈ X) ∧ LinearIndependent F2 f
  have hBases_disj : Set.PairwiseDisjoint (Sub9 : Set (Submodule F2 U)) Bases := by
    intro X hX Y hY hXY
    change Disjoint (Bases X) (Bases Y)
    rw [Finset.disjoint_left]
    intro f hfX hfY
    have hXr : Module.finrank F2 X = 9 := (Finset.mem_filter.mp hX).2
    have hYr : Module.finrank F2 Y = 9 := (Finset.mem_filter.mp hY).2
    obtain ⟨hmemX, hlin⟩ := (Finset.mem_filter.mp hfX).2
    obtain ⟨hmemY, _⟩ := (Finset.mem_filter.mp hfY).2
    have hspX : Submodule.span F2 (Set.range f) = X := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmemX i)
      · rw [finrank_span_eq_card hlin, Fintype.card_fin, hXr]
    have hspY : Submodule.span F2 (Set.range f) = Y := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmemY i)
      · rw [finrank_span_eq_card hlin, Fintype.card_fin, hYr]
    exact hXY (hspX.symm.trans hspY)
  have hSub9_mul : Sub9.card * 2 ^ 72 ≤ 2 ^ 531 := by
    have hcard_fun : Fintype.card (Fin 9 → U) = 2 ^ 531 := by
      rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, card_U, ← pow_mul]
    calc Sub9.card * 2 ^ 72
        = ∑ _X ∈ Sub9, (2 ^ 8) ^ 9 := by simp
      _ ≤ ∑ X ∈ Sub9, (Bases X).card := Finset.sum_le_sum fun X hX =>
          card_linIndep_ge X (Finset.mem_filter.mp hX).2 9 le_rfl
      _ = (Sub9.biUnion Bases).card := (Finset.card_biUnion hBases_disj).symm
      _ ≤ Fintype.card (Fin 9 → U) := Finset.card_le_univ _
      _ = 2 ^ 531 := hcard_fun
  have hSub9_le : Sub9.card ≤ 2 ^ 459 := by
    have h531 : 2 ^ 531 = 2 ^ 459 * 2 ^ 72 := by rw [← pow_add]
    rw [h531] at hSub9_mul
    exact Nat.le_of_mul_le_mul_right hSub9_mul (by positivity)
  let Bad : Finset Coeff :=
    Sub9.biUnion fun X => Finset.univ.filter fun c => IsCommonIsotropic c X
  have hpair_ge : 36 ≤ Fintype.card Pair59 := by
    have hI : (Finset.univ.filter fun i : Fin 59 => i.val < 9).card = 9 := by decide
    have h36 := card_pivPairs (Finset.univ.filter fun i : Fin 59 => i.val < 9) hI
    rw [← h36]
    exact Finset.card_le_univ _
  have hBad_lt : Bad.card < Fintype.card Coeff := by
    have hBad_le : Bad.card ≤ Sub9.card * 2 ^ (13 * (Fintype.card Pair59 - 36)) := by
      calc Bad.card
          ≤ ∑ X ∈ Sub9, (Finset.univ.filter fun c : Coeff => IsCommonIsotropic c X).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ Sub9, 2 ^ (13 * (Fintype.card Pair59 - 36)) :=
            Finset.sum_le_sum fun X hX =>
              card_commonIsotropic_le X (Finset.mem_filter.mp hX).2
        _ = Sub9.card * 2 ^ (13 * (Fintype.card Pair59 - 36)) := by simp
    have hCoeff_card : Fintype.card Coeff =
        2 ^ 468 * 2 ^ (13 * (Fintype.card Pair59 - 36)) := by
      have h1 : Fintype.card Coeff = 2 ^ (13 * Fintype.card Pair59) := by
        rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_fun,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_fin, show Fintype.card F2 = 2 from rfl, ← pow_mul, mul_comm]
      rw [h1, ← pow_add]
      congr 1
      omega
    rw [hCoeff_card]
    have h459_lt : (2 : ℕ) ^ 459 < (2 : ℕ) ^ 468 := pow_lt_pow_right₀ (by decide) (by decide)
    calc Bad.card
        ≤ Sub9.card * 2 ^ (13 * (Fintype.card Pair59 - 36)) := hBad_le
      _ ≤ 2 ^ 459 * 2 ^ (13 * (Fintype.card Pair59 - 36)) :=
          Nat.mul_le_mul_right _ hSub9_le
      _ < 2 ^ 468 * 2 ^ (13 * (Fintype.card Pair59 - 36)) :=
          Nat.mul_lt_mul_of_pos_right h459_lt (by positivity)
  have hne : Bad ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨c, hc⟩ : ∃ c : Coeff, c ∉ Bad := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨c, fun X hX hIso => hc ?_⟩
  exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIso⟩⟩

/-! ### Part 3: Muliarchyk's group `T` and semidirect product `G = T ⋊ ⟨σ⟩` of order `2 ^ 145` -/

private structure MuliT (c : Coeff) where
  u : U
  v : U
  z : W0
  w : W0
  deriving DecidableEq

private instance (c : Coeff) : Fintype (MuliT c) :=
  Fintype.ofEquiv (U × U × W0 × W0)
    { toFun := fun ⟨u, v, z, w⟩ => ⟨u, v, z, w⟩
      invFun := fun x => (x.u, x.v, x.z, x.w)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private lemma muliT_ext {c : Coeff} {x y : MuliT c}
    (hu : x.u = y.u) (hv : x.v = y.v) (hz : x.z = y.z) (hw : x.w = y.w) : x = y := by
  cases x; cases y; simp_all

private instance (c : Coeff) : Group (MuliT c) where
  mul x y := ⟨x.u + y.u, x.v + y.v, x.z + y.z + formA c x.u y.v, x.w + y.w + formA c y.v x.u⟩
  one := ⟨0, 0, 0, 0⟩
  inv x := ⟨x.u, x.v, x.z + formA c x.u x.v, x.w + formA c x.v x.u⟩
  mul_assoc x y z := by
    apply muliT_ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · show x.z + y.z + formA c x.u y.v + z.z + formA c (x.u + y.u) z.v =
        x.z + (y.z + z.z + formA c y.u z.v) + formA c x.u (y.v + z.v)
      rw [formA_add_left, formA_add_right]; abel
    · show x.w + y.w + formA c y.v x.u + z.w + formA c z.v (x.u + y.u) =
        x.w + (y.w + z.w + formA c z.v y.u) + formA c (y.v + z.v) x.u
      rw [formA_add_left, formA_add_right]; abel
  one_mul x := by
    apply muliT_ext
    · exact zero_add _
    · exact zero_add _
    · show 0 + x.z + formA c 0 x.v = x.z; rw [zero_add, formA_zero_left, add_zero]
    · show 0 + x.w + formA c x.v 0 = x.w; rw [zero_add, formA_zero_right, add_zero]
  mul_one x := by
    apply muliT_ext
    · exact add_zero _
    · exact add_zero _
    · show x.z + 0 + formA c x.u 0 = x.z; rw [add_zero, formA_zero_right, add_zero]
    · show x.w + 0 + formA c 0 x.u = x.w; rw [add_zero, formA_zero_left, add_zero]
  inv_mul_cancel x := by
    apply muliT_ext
    · exact u_add_self x.u
    · exact u_add_self x.v
    · show x.z + formA c x.u x.v + x.z + formA c x.u x.v = 0
      calc x.z + formA c x.u x.v + x.z + formA c x.u x.v
          = (x.z + x.z) + (formA c x.u x.v + formA c x.u x.v) := by abel
        _ = 0 := by rw [w0_add_self, w0_add_self, add_zero]
    · show x.w + formA c x.v x.u + x.w + formA c x.v x.u = 0
      calc x.w + formA c x.v x.u + x.w + formA c x.v x.u
          = (x.w + x.w) + (formA c x.v x.u + formA c x.v x.u) := by abel
        _ = 0 := by rw [w0_add_self, w0_add_self, add_zero]

@[simp] private lemma muliT_one_u (c : Coeff) : (1 : MuliT c).u = 0 := rfl
@[simp] private lemma muliT_one_v (c : Coeff) : (1 : MuliT c).v = 0 := rfl
@[simp] private lemma muliT_one_z (c : Coeff) : (1 : MuliT c).z = 0 := rfl
@[simp] private lemma muliT_one_w (c : Coeff) : (1 : MuliT c).w = 0 := rfl
@[simp] private lemma muliT_mul_u {c : Coeff} (x y : MuliT c) : (x * y).u = x.u + y.u := rfl
@[simp] private lemma muliT_mul_v {c : Coeff} (x y : MuliT c) : (x * y).v = x.v + y.v := rfl
@[simp] private lemma muliT_mul_z {c : Coeff} (x y : MuliT c) :
    (x * y).z = x.z + y.z + formA c x.u y.v := rfl
@[simp] private lemma muliT_mul_w {c : Coeff} (x y : MuliT c) :
    (x * y).w = x.w + y.w + formA c y.v x.u := rfl
@[simp] private lemma muliT_inv_u {c : Coeff} (x : MuliT c) : x⁻¹.u = x.u := rfl
@[simp] private lemma muliT_inv_v {c : Coeff} (x : MuliT c) : x⁻¹.v = x.v := rfl
@[simp] private lemma muliT_inv_z {c : Coeff} (x : MuliT c) :
    x⁻¹.z = x.z + formA c x.u x.v := rfl
@[simp] private lemma muliT_inv_w {c : Coeff} (x : MuliT c) :
    x⁻¹.w = x.w + formA c x.v x.u := rfl

private def swapAuto (c : Coeff) (x : MuliT c) : MuliT c :=
  ⟨x.v, x.u, x.w + formA c x.v x.u, x.z + formA c x.u x.v⟩

private lemma swapAuto_mul (c : Coeff) (x y : MuliT c) :
    swapAuto c (x * y) = swapAuto c x * swapAuto c y := by
  apply muliT_ext
  · rfl
  · rfl
  · simp only [swapAuto, muliT_mul_u, muliT_mul_v, muliT_mul_z, muliT_mul_w,
      formA_add_left, formA_add_right]
    have hcancel : formA c y.v x.u + formA c y.v x.u = 0 := w0_add_self _
    calc x.w + y.w + formA c y.v x.u +
            (formA c x.v x.u + formA c y.v x.u + (formA c x.v y.u + formA c y.v y.u))
        = x.w + formA c x.v x.u + (y.w + formA c y.v y.u) + formA c x.v y.u +
            (formA c y.v x.u + formA c y.v x.u) := by abel
      _ = x.w + formA c x.v x.u + (y.w + formA c y.v y.u) + formA c x.v y.u := by
            rw [hcancel, add_zero]
  · simp only [swapAuto, muliT_mul_u, muliT_mul_v, muliT_mul_z, muliT_mul_w,
      formA_add_left, formA_add_right]
    have hcancel : formA c x.u y.v + formA c x.u y.v = 0 := w0_add_self _
    calc x.z + y.z + formA c x.u y.v +
            (formA c x.u x.v + formA c y.u x.v + (formA c x.u y.v + formA c y.u y.v))
        = x.z + formA c x.u x.v + (y.z + formA c y.u y.v) + formA c y.u x.v +
            (formA c x.u y.v + formA c x.u y.v) := by abel
      _ = x.z + formA c x.u x.v + (y.z + formA c y.u y.v) + formA c y.u x.v := by
            rw [hcancel, add_zero]

private lemma swapAuto_one (c : Coeff) : swapAuto c 1 = 1 := by
  apply muliT_ext <;> simp [swapAuto, formA_zero_left]

private lemma swapAuto_invol (c : Coeff) (x : MuliT c) : swapAuto c (swapAuto c x) = x := by
  apply muliT_ext
  · rfl
  · rfl
  · simp only [swapAuto]
    rw [add_assoc, w0_add_self, add_zero]
  · simp only [swapAuto]
    rw [add_assoc, w0_add_self, add_zero]

private def swapAct (c : Coeff) (ε : Bool) (x : MuliT c) : MuliT c :=
  if ε then swapAuto c x else x

private lemma swapAct_mul (c : Coeff) (ε : Bool) (x y : MuliT c) :
    swapAct c ε (x * y) = swapAct c ε x * swapAct c ε y := by
  cases ε <;> simp [swapAct, swapAuto_mul]

private lemma swapAct_one (c : Coeff) (ε : Bool) : swapAct c ε 1 = 1 := by
  cases ε <;> simp [swapAct, swapAuto_one]

private lemma swapAct_xor (c : Coeff) (ε η : Bool) (x : MuliT c) :
    swapAct c (xor ε η) x = swapAct c ε (swapAct c η x) := by
  cases ε <;> cases η <;> simp [swapAct, swapAuto_invol]

private structure MuliG (c : Coeff) where
  t : MuliT c
  e : Bool
  deriving DecidableEq

private instance (c : Coeff) : Fintype (MuliG c) :=
  Fintype.ofEquiv (MuliT c × Bool)
    { toFun := fun ⟨t, e⟩ => ⟨t, e⟩
      invFun := fun g => (g.t, g.e)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma muliG_ext {c : Coeff} {x y : MuliG c} (ht : x.t = y.t) (he : x.e = y.e) : x = y := by
  cases x; cases y; simp_all

private instance (c : Coeff) : Group (MuliG c) where
  mul x y := ⟨x.t * swapAct c x.e y.t, xor x.e y.e⟩
  one := ⟨1, false⟩
  inv x := ⟨swapAct c x.e x.t⁻¹, x.e⟩
  mul_assoc x y z := by
    apply muliG_ext
    · show x.t * swapAct c x.e y.t * swapAct c (xor x.e y.e) z.t =
        x.t * swapAct c x.e (y.t * swapAct c y.e z.t)
      rw [swapAct_mul, ← swapAct_xor, mul_assoc]
    · exact Bool.xor_assoc x.e y.e z.e
  one_mul x := by
    apply muliG_ext
    · show 1 * swapAct c false x.t = x.t; simp [swapAct]
    · exact Bool.false_xor x.e
  mul_one x := by
    apply muliG_ext
    · show x.t * swapAct c x.e 1 = x.t; rw [swapAct_one, mul_one]
    · exact Bool.xor_false x.e
  inv_mul_cancel x := by
    apply muliG_ext
    · show swapAct c x.e x.t⁻¹ * swapAct c x.e x.t = 1
      rw [← swapAct_mul, inv_mul_cancel, swapAct_one]
    · exact Bool.xor_self x.e

@[simp] private lemma muliG_one_t (c : Coeff) : (1 : MuliG c).t = 1 := rfl
@[simp] private lemma muliG_one_e (c : Coeff) : (1 : MuliG c).e = false := rfl
@[simp] private lemma muliG_mul_t {c : Coeff} (x y : MuliG c) :
    (x * y).t = x.t * swapAct c x.e y.t := rfl
@[simp] private lemma muliG_mul_e {c : Coeff} (x y : MuliG c) :
    (x * y).e = xor x.e y.e := rfl
@[simp] private lemma muliG_inv_t {c : Coeff} (x : MuliG c) :
    x⁻¹.t = swapAct c x.e x.t⁻¹ := rfl
@[simp] private lemma muliG_inv_e {c : Coeff} (x : MuliG c) :
    x⁻¹.e = x.e := rfl

private lemma card_muliG (c : Coeff) : Nat.card (MuliG c) = 2 ^ 145 := by
  rw [Nat.card_eq_fintype_card]
  have hT : Fintype.card (MuliT c) = 2 ^ 144 := by
    have h1 : Fintype.card (MuliT c) = Fintype.card (U × U × W0 × W0) :=
      Fintype.card_congr
        { toFun := fun x => (x.u, x.v, x.z, x.w)
          invFun := fun ⟨u, v, z, w⟩ => ⟨u, v, z, w⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_U, card_W0]
    simp only [← pow_add]
  have hG : Fintype.card (MuliG c) = Fintype.card (MuliT c × Bool) :=
    Fintype.card_congr
      { toFun := fun g => (g.t, g.e)
        invFun := fun ⟨t, e⟩ => ⟨t, e⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hG, Fintype.card_prod, hT, Fintype.card_bool]
  rw [← pow_succ]

private lemma isPGroup_muliG (c : Coeff) : IsPGroup 2 (MuliG c) :=
  IsPGroup.of_card (card_muliG c)

/-! ### Part 4: Commutator identities and upper bound `|B| ≤ 2 ^ 42` for abelian normal `B ⊴ G` -/

/-- If two elements of `MuliT c` commute in `MuliG c`, their bilinear commutator coordinates vanish. -/
private lemma comm_muliT_eq {c : Coeff} {x y : MuliT c}
    (h : (⟨x, false⟩ : MuliG c) * ⟨y, false⟩ = ⟨y, false⟩ * ⟨x, false⟩) :
    formA c x.u y.v = formA c y.u x.v ∧ formA c y.v x.u = formA c x.v y.u := by
  have ht : x * y = y * x := by
    have := congrArg MuliG.t h
    simpa [swapAct] using this
  have hz : x.z + y.z + formA c x.u y.v = y.z + x.z + formA c y.u x.v :=
    congrArg MuliT.z ht
  have hw : x.w + y.w + formA c y.v x.u = y.w + x.w + formA c x.v y.u :=
    congrArg MuliT.w ht
  rw [add_comm y.z x.z] at hz
  rw [add_comm y.w x.w] at hw
  exact ⟨add_left_cancel hz, add_left_cancel hw⟩

/-- Commutator `t⁻¹ * x⁻¹ * t * x` when `t = (u, 0, 0, 0, false)` and `x.e = true`
lies in `T` and has `(u, u)` in its first two coordinates. -/
private lemma comm_with_odd {c : Coeff} (u : U) (x : MuliG c) (hxe : x.e = true) :
    let g : MuliG c := ⟨⟨u, 0, 0, 0⟩, false⟩
    (g⁻¹ * x⁻¹ * g * x).e = false ∧
    (g⁻¹ * x⁻¹ * g * x).t.u = u ∧
    (g⁻¹ * x⁻¹ * g * x).t.v = u := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · simp [g, hxe]
  · simp only [g, muliG_mul_t, muliG_mul_e, muliG_inv_t, muliG_inv_e,
      muliT_mul_u, muliT_inv_u, hxe, Bool.false_xor, Bool.xor_false, swapAct, ↓reduceIte, swapAuto]
    calc u + x.t.v + 0 + x.t.v = u + (x.t.v + x.t.v) := by abel
      _ = u := by rw [u_add_self, add_zero]
  · simp only [g, muliG_mul_t, muliG_mul_e, muliG_inv_t, muliG_inv_e,
      muliT_mul_v, muliT_inv_v, hxe, Bool.false_xor, Bool.xor_false, swapAct, ↓reduceIte, swapAuto]
    calc 0 + x.t.u + u + x.t.u = u + (x.t.u + x.t.u) := by abel
      _ = u := by rw [u_add_self, add_zero]

/-- Every abelian normal subgroup `B` of `MuliG c` is contained in `T` (i.e. `x.e = false`). -/
private lemma normal_abelian_le_T {c : Coeff}
    (hc : ∀ X : Submodule F2 U, Module.finrank F2 X = 9 → ¬ IsCommonIsotropic c X)
    (B : Subgroup (MuliG c)) (hN : B.Normal) (hAb : IsMulCommutative B) :
    ∀ x ∈ B, x.e = false := by
  intro x hx
  by_contra hxe
  have hxe' : x.e = true := Bool.eq_true_of_not_eq_false hxe
  have hmem_comm : ∀ u : U,
      (⟨⟨u, 0, 0, 0⟩, false⟩ : MuliG c)⁻¹ * x⁻¹ * ⟨⟨u, 0, 0, 0⟩, false⟩ * x ∈ B := by
    intro u
    let g : MuliG c := ⟨⟨u, 0, 0, 0⟩, false⟩
    have h1 : g⁻¹ * x⁻¹ * (g⁻¹)⁻¹ ∈ B := hN.conj_mem x⁻¹ (B.inv_mem hx) g⁻¹
    simpa [inv_inv] using B.mul_mem h1 hx
  have hall : ∀ u v : U, formS c u v = 0 := by
    intro u v
    let cu := (⟨⟨u, 0, 0, 0⟩, false⟩ : MuliG c)⁻¹ * x⁻¹ * ⟨⟨u, 0, 0, 0⟩, false⟩ * x
    let cv := (⟨⟨v, 0, 0, 0⟩, false⟩ : MuliG c)⁻¹ * x⁻¹ * ⟨⟨v, 0, 0, 0⟩, false⟩ * x
    have hcuB : cu ∈ B := hmem_comm u
    have hcvB : cv ∈ B := hmem_comm v
    have hcomm : cu * cv = cv * cu := by
      have := hAb.is_comm.comm ⟨cu, hcuB⟩ ⟨cv, hcvB⟩
      exact congrArg Subtype.val this
    obtain ⟨hue, huu, huv⟩ := comm_with_odd u x hxe'
    obtain ⟨hve, hvu, hvv⟩ := comm_with_odd v x hxe'
    have hcu_eq : cu = ⟨cu.t, false⟩ := muliG_ext rfl hue
    have hcv_eq : cv = ⟨cv.t, false⟩ := muliG_ext rfl hve
    rw [hcu_eq, hcv_eq] at hcomm
    have hAeq := (comm_muliT_eq hcomm).1
    rw [huu, huv, hvu, hvv] at hAeq
    simp only [formS, hAeq, w0_add_self]
  let X9 : Submodule F2 U :=
    { carrier := { u : U | ∀ i : Fin 59, 9 ≤ i.val → u i = 0 }
      add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun r {a} ha i hi => by simp [ha i hi] }
  have hX9_rank : Module.finrank F2 X9 = 9 := by
    let e : X9 ≃ₗ[F2] (Fin 9 → F2) :=
      { toFun := fun u i => u.1 ⟨i.val, by omega⟩
        invFun := fun v =>
          ⟨fun j => if hj : j.val < 9 then v ⟨j.val, hj⟩ else 0,
           fun j hj => by simp [show ¬ j.val < 9 by omega]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun u => by
          apply Subtype.ext; funext j
          by_cases hj : j.val < 9
          · simp [hj]
          · simp [hj, u.2 j (by omega)]
        right_inv := fun v => by funext i; simp [i.isLt] }
    rw [e.finrank_eq]
    simp
  exact hc X9 hX9_rank (fun u _ v _ => hall u v)

open Classical in
/-- Every abelian normal subgroup `B` of `MuliG c` has order at most `2 ^ 42`. -/
private lemma card_normal_abelian_le {c : Coeff}
    (hc : ∀ X : Submodule F2 U, Module.finrank F2 X = 9 → ¬ IsCommonIsotropic c X)
    (B : Subgroup (MuliG c)) (hN : B.Normal) (hAb : IsMulCommutative B) :
    Nat.card B ≤ 2 ^ 42 := by
  have hBT : ∀ x ∈ B, x.e = false := normal_abelian_le_T hc B hN hAb
  let L_set : Set (U × U) := { p | ∃ x ∈ B, x.t.u = p.1 ∧ x.t.v = p.2 }
  have hL_zero : (0, 0) ∈ L_set := ⟨1, B.one_mem, rfl, rfl⟩
  have hL_add : ∀ {p q}, p ∈ L_set → q ∈ L_set → p + q ∈ L_set := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨x, hxB, hxu, hxv⟩ ⟨y, hyB, hyu, hyv⟩
    refine ⟨x * y, B.mul_mem hxB hyB, ?_, ?_⟩
    · simp [hBT x hxB, swapAct, hxu, hyu]
    · simp [hBT x hxB, swapAct, hxv, hyv]
  let L : Submodule F2 (U × U) :=
    { carrier := L_set
      add_mem' := hL_add
      zero_mem' := hL_zero
      smul_mem' := fun r {p} hp => by
        rcases f2_eq_zero_or_one r with rfl | rfl
        · rw [zero_smul]; exact hL_zero
        · rw [one_smul]; exact hp }
  have hL_swap : ∀ u v : U, (u, v) ∈ L → (v, u) ∈ L := by
    rintro u v ⟨x, hxB, hxu, hxv⟩
    let σg : MuliG c := ⟨1, true⟩
    have hconj : σg * x * σg⁻¹ ∈ B := hN.conj_mem x hxB σg
    refine ⟨σg * x * σg⁻¹, hconj, ?_, ?_⟩
    · have hxe := hBT x hxB
      simp [σg, hxe, swapAct, swapAuto, hxv]
    · have hxe := hBT x hxB
      simp [σg, hxe, swapAct, swapAuto, hxu]
  let X : Submodule F2 U :=
    { carrier := { u : U | (u, u) ∈ L }
      add_mem' := fun {a b} ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      smul_mem' := fun r {a} ha => L.smul_mem r ha }
  have hX_iso : IsCommonIsotropic c X := by
    intro u hu v hv
    obtain ⟨x, hxB, hxu, hxv⟩ := hu
    obtain ⟨y, hyB, hyu, hyv⟩ := hv
    have hcomm : x * y = y * x := by
      have := hAb.is_comm.comm ⟨x, hxB⟩ ⟨y, hyB⟩
      exact congrArg Subtype.val this
    have hx_eq : x = ⟨x.t, false⟩ := muliG_ext rfl (hBT x hxB)
    have hy_eq : y = ⟨y.t, false⟩ := muliG_ext rfl (hBT y hyB)
    rw [hx_eq, hy_eq] at hcomm
    have hAeq := (comm_muliT_eq hcomm).1
    rw [hxu, hxv, hyu, hyv] at hAeq
    simp only [formS, hAeq, w0_add_self]
  have hX_rank : Module.finrank F2 X ≤ 8 := by
    by_contra hgt
    push Not at hgt
    let bX := Module.finBasis F2 X
    let emb : Fin 9 ↪ Fin (Module.finrank F2 X) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun i j h =>
        Fin.ext (congrArg (fun x : Fin (Module.finrank F2 X) => x.val) h)⟩
    let X' : Submodule F2 U := Submodule.span F2 (Set.range fun i : Fin 9 => (bX (emb i) : U))
    have hlin' : LinearIndependent F2 (fun i : Fin 9 => (bX (emb i) : U)) := by
      have h1 : LinearIndependent F2 (fun i : Fin 9 => bX (emb i)) :=
        bX.linearIndependent.comp emb emb.injective
      exact h1.map' X.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hX'_rank : Module.finrank F2 X' = 9 := by
      rw [finrank_span_eq_card hlin', Fintype.card_fin]
    have hX'_le : X' ≤ X :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bX (emb i)).2)
    exact hc X' hX'_rank (fun u hu v hv => hX_iso u (hX'_le hu) v (hX'_le hv))
  let φ : L →ₗ[F2] X :=
    { toFun := fun p => ⟨p.1.1 + p.1.2, by
        have h1 : (p.1.1, p.1.2) ∈ L := p.2
        have h2 : (p.1.2, p.1.1) ∈ L := hL_swap p.1.1 p.1.2 h1
        have h3 : (p.1.1 + p.1.2, p.1.2 + p.1.1) ∈ L := L.add_mem h1 h2
        rw [add_comm p.1.2 p.1.1] at h3
        exact h3⟩
      map_add' := fun p q => by apply Subtype.ext; dsimp; abel
      map_smul' := fun r p => by apply Subtype.ext; dsimp; rw [smul_add] }
  have hker_card : Fintype.card (LinearMap.ker φ) ≤ Fintype.card X := by
    let ψ : LinearMap.ker φ → X := fun p => ⟨p.1.1.1, by
      have h0 : p.1.1.1 + p.1.1.2 = 0 := congrArg Subtype.val p.2
      have heq : p.1.1.1 = p.1.1.2 := by
        ext i; exact f2_eq_of_add_eq_zero (congrFun h0 i)
      have hmem : (p.1.1.1, p.1.1.2) ∈ L := p.1.2
      rw [← heq] at hmem
      exact hmem⟩
    have hψ_inj : Function.Injective ψ := by
      intro p q hpq
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact congrArg Subtype.val hpq
      · have hp0 : p.1.1.1 + p.1.1.2 = 0 := congrArg Subtype.val p.2
        have hq0 : q.1.1.1 + q.1.1.2 = 0 := congrArg Subtype.val q.2
        have hpeq : p.1.1.1 = p.1.1.2 := by ext i; exact f2_eq_of_add_eq_zero (congrFun hp0 i)
        have hqeq : q.1.1.1 = q.1.1.2 := by ext i; exact f2_eq_of_add_eq_zero (congrFun hq0 i)
        rw [← hpeq, ← hqeq]
        exact congrArg Subtype.val hpq
    exact Fintype.card_le_of_injective ψ hψ_inj
  have hL_card : Fintype.card L ≤ 2 ^ 16 := by
    have hrank : Module.finrank F2 L =
        Module.finrank F2 (LinearMap.ker φ) + Module.finrank F2 (LinearMap.range φ) := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      omega
    have h1 : Fintype.card L = Fintype.card (LinearMap.ker φ) * Fintype.card (LinearMap.range φ) := by
      rw [Module.card_eq_pow_finrank (K := F2) (V := L),
          Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker φ),
          Module.card_eq_pow_finrank (K := F2) (V := LinearMap.range φ),
          hrank, pow_add]
    have h2 : Fintype.card (LinearMap.range φ) ≤ Fintype.card X :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hX_card : Fintype.card X ≤ 2 ^ 8 := by
      rw [Module.card_eq_pow_finrank (K := F2) (V := X), show Fintype.card F2 = 2 from rfl]
      exact Nat.pow_le_pow_right (by omega) hX_rank
    calc Fintype.card L
        = Fintype.card (LinearMap.ker φ) * Fintype.card (LinearMap.range φ) := h1
      _ ≤ Fintype.card X * Fintype.card X := Nat.mul_le_mul hker_card h2
      _ ≤ 2 ^ 8 * 2 ^ 8 := Nat.mul_le_mul hX_card hX_card
      _ = 2 ^ 16 := by norm_num
  let embedB : B → L × W0 × W0 :=
    fun x => (⟨(x.1.t.u, x.1.t.v), ⟨x.1, x.2, rfl, rfl⟩⟩, x.1.t.z, x.1.t.w)
  have hembedB_inj : Function.Injective embedB := by
    intro x y hEq
    apply Subtype.ext
    apply muliG_ext
    · apply muliT_ext
      · exact congrArg (fun p => p.1.1.1) hEq
      · exact congrArg (fun p => p.1.1.2) hEq
      · exact congrArg (fun p => p.2.1) hEq
      · exact congrArg (fun p => p.2.2) hEq
    · rw [hBT x.1 x.2, hBT y.1 y.2]
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card B
      ≤ Fintype.card (L × W0 × W0) := Fintype.card_le_of_injective embedB hembedB_inj
    _ = Fintype.card L * (Fintype.card W0 * Fintype.card W0) := by
        simp [Fintype.card_prod]
    _ = Fintype.card L * 2 ^ 26 := by
        rw [card_W0, ← pow_add]
    _ ≤ 2 ^ 16 * 2 ^ 26 := Nat.mul_le_mul_right _ hL_card
    _ = 2 ^ 42 := by norm_num

/-! ### Part 5: Large elementary abelian subgroup `H ≤ G` of order `2 ^ 85` -/

private def largeAbelianSubgroup (c : Coeff) : Subgroup (MuliG c) where
  carrier := { g | g.e = false ∧ g.t.v = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · simp [hx.1, hy.1]
    · simp [hx.1, swapAct, hx.2, hy.2]
  inv_mem' {x} hx := by
    refine ⟨hx.1, ?_⟩
    simp [hx.1, swapAct, hx.2]

private lemma isMulCommutative_largeAbelianSubgroup (c : Coeff) :
    IsMulCommutative (largeAbelianSubgroup c) := by
  refine ⟨⟨fun x y => ?_⟩⟩
  apply Subtype.ext
  apply muliG_ext
  · apply muliT_ext
    · simp [x.2.1, y.2.1, swapAct, add_comm]
    · simp [x.2.1, y.2.1, swapAct, x.2.2, y.2.2]
    · simp [x.2.1, y.2.1, swapAct, x.2.2, y.2.2, formA_zero_right, add_comm]
    · simp [x.2.1, y.2.1, swapAct, x.2.2, y.2.2, formA_zero_left, add_comm]
  · simp [x.2.1, y.2.1]

open Classical in
private lemma card_largeAbelianSubgroup (c : Coeff) :
    Nat.card (largeAbelianSubgroup c) = 2 ^ 85 := by
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card (largeAbelianSubgroup c) = Fintype.card (U × W0 × W0) :=
    Fintype.card_congr
      { toFun := fun x => (x.1.t.u, x.1.t.z, x.1.t.w)
        invFun := fun ⟨u, z, w⟩ => ⟨⟨⟨u, 0, z, w⟩, false⟩, ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨⟨⟨u, v, z, w⟩, e⟩, ⟨he, hv⟩⟩ => by
          apply Subtype.ext; apply muliG_ext
          · dsimp only at hv ⊢
            exact muliT_ext rfl hv.symm rfl rfl
          · exact he.symm
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [heq, Fintype.card_prod, Fintype.card_prod, card_U, card_W0]
  simp only [← pow_add]

/-! ### Part 6: Main theorem -/

set_option linter.unusedVariables false in
/--
Let $G$ be a finite $p$-group and assume that all abelian normal subgroups of $G$
have order at most $p^k$. Is it true that every abelian subgroup of $G$ has order at most
$p^{2k}$?

The answer is no. Muliarchyk's Proposition 6.1 gives a finite $2$-group of order
$2^{145}$ whose abelian normal subgroups have order at most $2^{42}$, but which
contains an elementary abelian subgroup of order $2^{85} > 2^{84}$.
-/
theorem kourovka_20_76 :
    ¬ (∀ (p : ℕ) (hp : p.Prime) (G : Type) (_ : Group G) (hg : IsPGroup p G) (_ : Finite G) (k : ℕ)
    (h : ∀ H: Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k),
    (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k))) := by
  intro hall
  obtain ⟨c, hc⟩ := exists_good_coeff
  have hbound :=
    hall 2 Nat.prime_two (MuliG c) inferInstance (isPGroup_muliG c) inferInstance 42
      (fun B ⟨hN, hAb⟩ => card_normal_abelian_le hc B hN hAb)
      (largeAbelianSubgroup c) (isMulCommutative_largeAbelianSubgroup c)
  rw [card_largeAbelianSubgroup c] at hbound
  omega

end Kourovka.«20.76»
