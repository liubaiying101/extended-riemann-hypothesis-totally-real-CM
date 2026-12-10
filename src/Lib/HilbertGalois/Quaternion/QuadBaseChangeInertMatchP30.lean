module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma inertResNorm_surj_and_ker_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    let N := inertResNorm hd h2 hσ hwσ hinert
    Function.Surjective N ∧ Nat.card (MonoidHom.ker N) = (w.below F).q + 1 := by
  intro N
  let v := w.below F
  let _ := Fintype.ofFinite (New.ResField v)
  let _ := Fintype.ofFinite (New.ResField w)
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  have hq_gt : 1 < v.q := by
    rw [← New.card_ResField v, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hker_le : Nat.card (MonoidHom.ker N) ≤ v.q + 1 := by
    let P : Polynomial (New.ResField w) := Polynomial.X ^ (v.q + 1) - 1
    have hP_deg : P.natDegree = v.q + 1 := by
      dsimp only [P]
      rw [← Polynomial.C_1, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    let toRoot : MonoidHom.ker N → New.ResField w := fun u ↦ u.1.1
    have hinj : Function.Injective toRoot := fun a b h ↦ Subtype.ext (Units.ext h)
    have hmem : ∀ u : MonoidHom.ker N, toRoot u ∈ P.roots := by
      intro u
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      dsimp only [P, toRoot]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      have hu : u.1.1 * inertResSigma (F := F) hwσ u.1.1 = 1 := by
        rw [← inertResNorm_spec hd h2 hσ hwσ hinert u, u.2, Units.val_one, map_one]
      rwa [hgal.1 u.1.1, ← pow_succ'] at hu
    have hsub : Finset.univ.image toRoot ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (hmem u)
    calc Nat.card (MonoidHom.ker N)
        = Fintype.card (MonoidHom.ker N) := Nat.card_eq_fintype_card
      _ = (Finset.univ.image toRoot).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = v.q + 1 := hP_deg
  have hprod : Nat.card (MonoidHom.ker N) * Nat.card (N.range) = v.q ^ 2 - 1 := by
    have hcard_w : Nat.card (New.ResField w)ˣ = v.q ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        New.card_ResField, hinert]
    have heqv := QuotientGroup.quotientKerEquivRange N
    have hidx : (MonoidHom.ker N).index = Nat.card N.range := Nat.card_congr heqv.toEquiv
    calc Nat.card (MonoidHom.ker N) * Nat.card (N.range)
        = Nat.card (MonoidHom.ker N) * (MonoidHom.ker N).index := by rw [hidx]
      _ = Nat.card (New.ResField w)ˣ := (MonoidHom.ker N).card_mul_index
      _ = v.q ^ 2 - 1 := hcard_w
  have hrng_le : Nat.card (N.range) ≤ v.q - 1 := by
    have hcard_v : Nat.card (New.ResField v)ˣ = v.q - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, New.card_ResField]
    rw [← hcard_v]
    exact Nat.card_le_card_of_injective (fun x : N.range ↦ x.1) Subtype.val_injective
  have hsq_eq : (v.q + 1) * (v.q - 1) = v.q ^ 2 - 1 := by
    have h1 : (v.q + 1) * (v.q - 1) + 1 = v.q ^ 2 := by
      zify [le_of_lt hq_gt]; ring
    omega
  have hrng_eq : Nat.card (N.range) = v.q - 1 := by
    nlinarith [show 0 < v.q - 1 by omega]
  have hker_eq : Nat.card (MonoidHom.ker N) = v.q + 1 := by
    nlinarith [show 0 < v.q - 1 by omega]
  have hsurj : Function.Surjective N := by
    intro y
    let _ := Fintype.ofFinite N.range
    have hcard_eq : Fintype.card N.range = Fintype.card (New.ResField v)ˣ := by
      rw [← Nat.card_eq_fintype_card, hrng_eq, Fintype.card_units, ← Nat.card_eq_fintype_card,
        New.card_ResField]
    obtain ⟨⟨x, hx⟩, hxy⟩ := ((Fintype.bijective_iff_injective_and_card
      (Subtype.val : N.range → (New.ResField v)ˣ)).mpr ⟨Subtype.val_injective, hcard_eq⟩).2 y
    rw [← hxy]
    exact hx
  exact ⟨hsurj, hker_eq⟩

noncomputable def inertResTrace {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    New.ResField w →+ New.ResField (w.below F) :=
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  let trFun (y : New.ResField w) : New.ResField (w.below F) :=
    ((hgal.2.1 (y + resSigma y)).mp (by rw [map_add, inertResSigma_sq hσ hwσ, add_comm])).choose
  have htrSpec (y : New.ResField w) : resIncl (trFun y) = y + resSigma y :=
    ((hgal.2.1 (y + resSigma y)).mp (by rw [map_add, inertResSigma_sq hσ hwσ, add_comm])).choose_spec
  { toFun := trFun
    map_zero' := resIncl.injective <| by
      rw [htrSpec 0, map_zero, add_zero, map_zero]
    map_add' := fun x y ↦ resIncl.injective <| by
      rw [map_add, htrSpec (x + y), htrSpec x, htrSpec y, map_add]
      ring }

lemma inertResTrace_spec {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) (y : New.ResField w) :
    inertResIncl hd h2 hσ hwσ hinert (inertResTrace hd h2 hσ hwσ hinert y) =
      y + inertResSigma (F := F) hwσ y := by
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  have hfix : inertResSigma (F := F) hwσ (y + inertResSigma (F := F) hwσ y) =
      y + inertResSigma (F := F) hwσ y := by
    rw [map_add, inertResSigma_sq hσ hwσ, add_comm]
  exact ((hgal.2.1 _).mp hfix).choose_spec

lemma inertResTrace_smul {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) (a : New.ResField (w.below F)) (y : New.ResField w) :
    inertResTrace hd h2 hσ hwσ hinert (inertResIncl hd h2 hσ hwσ hinert a * y) =
      a * inertResTrace hd h2 hσ hwσ hinert y := by
  apply (inertResIncl hd h2 hσ hwσ hinert).injective
  rw [(inertResIncl hd h2 hσ hwσ hinert).map_mul,
    inertResTrace_spec hd h2 hσ hwσ hinert,
    inertResTrace_spec hd h2 hσ hwσ hinert,
    (inertResSigma (F := F) hwσ).map_mul,
    inertResSigma_comp_incl hd h2 hσ hwσ hinert]
  ring

lemma inertResTrace_surj_and_ker_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    let Tr := inertResTrace hd h2 hσ hwσ hinert
    Function.Surjective Tr ∧
    Nat.card (AddMonoidHom.ker Tr) = (w.below F).q ∧
    ∀ u : New.ResField w, u ≠ 0 → inertResSigma (F := F) hwσ u = -u →
      Set.range (fun a : New.ResField (w.below F) ↦
        inertResIncl hd h2 hσ hwσ hinert a * u) = (AddMonoidHom.ker Tr : Set (New.ResField w)) := by
  intro Tr
  let v := w.below F
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  let _ := Fintype.ofFinite (New.ResField v)
  let _ := Fintype.ofFinite (New.ResField w)
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  obtain ⟨θ, _, _, hθ_diff_v, _⟩ := hgal.2.2
  have h2_incl : resIncl (2 : New.ResField v) = (2 : New.ResField w) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have hne0 : ∃ y₀ : New.ResField w, Tr y₀ ≠ 0 := by
    by_cases h2ne : (2 : New.ResField v) ≠ 0
    · refine ⟨1, fun h0 ↦ h2ne ?_⟩
      apply resIncl.injective
      rw [h2_incl, map_zero, ← show resIncl (Tr 1) = 0 from by rw [h0, map_zero],
        inertResTrace_spec, map_one, one_add_one_eq_two]
    · rw [not_not] at h2ne
      refine ⟨New.residueOrZero θ.1, fun h0 ↦ ?_⟩
      have hsum0 : New.residueOrZero θ.1 + resSigma (New.residueOrZero θ.1) = 0 := by
        rw [← inertResTrace_spec hd h2 hσ hwσ hinert, h0, map_zero]
      have hdiff0 : resSigma (New.residueOrZero θ.1) - New.residueOrZero θ.1 = 0 := by
        have h2w : (2 : New.ResField w) = 0 := by rw [← h2_incl, h2ne, map_zero]
        linear_combination hsum0 - (New.residueOrZero θ.1) * h2w
      have h_lt : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1 - θ.1) < 1 := by
        have hσθ_int : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1) ≤ 1 := by
          rw [v_locSigma F hwσ]; exact θ.2
        refine (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hσθ_int θ.2)).mp ?_
        rw [residueOrZero_sub_of_le hσθ_int θ.2, ← inertResSigma_residueOrZero hwσ θ]
        exact hdiff0
      rw [hθ_diff_v] at h_lt
      exact lt_irrefl 1 h_lt
  obtain ⟨y₀, hy₀⟩ := hne0
  have hsurj : Function.Surjective Tr := fun b ↦
    ⟨resIncl (b / Tr y₀) * y₀, by rw [inertResTrace_smul, div_mul_cancel₀ _ hy₀]⟩
  have hker_card : Nat.card (AddMonoidHom.ker Tr) = v.q := by
    have heqv := QuotientAddGroup.quotientKerEquivOfSurjective Tr hsurj
    have hidx : (AddMonoidHom.ker Tr).index = Nat.card (New.ResField v) := Nat.card_congr heqv.toEquiv
    have hprod : Nat.card (New.ResField w) = Nat.card (AddMonoidHom.ker Tr) * Nat.card (New.ResField v) := by
      calc Nat.card (New.ResField w)
          = Nat.card (AddMonoidHom.ker Tr) * (AddMonoidHom.ker Tr).index :=
            (AddMonoidHom.ker Tr).card_mul_index.symm
        _ = Nat.card (AddMonoidHom.ker Tr) * Nat.card (New.ResField v) := by rw [hidx]
    rw [New.card_ResField, New.card_ResField, hinert, sq] at hprod
    have hq_pos : 0 < v.q := by
      rw [← New.card_ResField v, Nat.card_eq_fintype_card]; exact Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_right hq_pos hprod.symm
  refine ⟨hsurj, hker_card, fun u hu hσu ↦ ?_⟩
  have hsub : Set.range (fun a : New.ResField v ↦ resIncl a * u) ⊆ (AddMonoidHom.ker Tr : Set (New.ResField w)) := by
    rintro _ ⟨a, rfl⟩
    change Tr (resIncl a * u) = 0
    apply resIncl.injective
    rw [inertResTrace_spec, map_mul, inertResSigma_comp_incl, hσu, map_zero]
    ring
  have hinj : Function.Injective (fun a : New.ResField v ↦ resIncl a * u) := fun a₁ a₂ h ↦
    resIncl.injective (mul_right_cancel₀ hu h)
  let R := Set.range (fun a : New.ResField v ↦ resIncl a * u)
  let _ := Fintype.ofFinite R
  have hcard_eq : Fintype.card R = Fintype.card (AddMonoidHom.ker Tr) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.ofInjective _ hinj).symm, New.card_ResField, hker_card]
  exact Set.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)

lemma locInt_mulLeft_pow_iff {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (ϖ : New.LocInt u) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1)) (k : ℕ) (a : New.LocInt u) :
    a ∈ (AddMonoidHom.mulLeft (ϖ ^ k)).range ↔ Valued.v a.1 ≤ WithZero.exp (-(k : ℤ)) := by
  have hϖ_ne : ϖ.1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  constructor
  · rintro ⟨z, rfl⟩
    change Valued.v (ϖ.1 ^ k * z.1) ≤ WithZero.exp (-(k : ℤ))
    rw [map_mul, map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul,
      show (k : ℤ) * -1 = -(k : ℤ) by ring]
    calc WithZero.exp (-(k : ℤ)) * Valued.v z.1 ≤ WithZero.exp (-(k : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left z.2 zero_le
      _ = WithZero.exp (-(k : ℤ)) := mul_one _
  · intro hle
    have hq : Valued.v (ϖ.1 ^ (-((k : ℤ))) * a.1) ≤ 1 := by
      rw [map_mul, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul,
        show -((k : ℤ)) * -1 = (k : ℤ) by ring]
      calc WithZero.exp (k : ℤ) * Valued.v a.1
          ≤ WithZero.exp (k : ℤ) * WithZero.exp (-(k : ℤ)) := mul_le_mul_of_nonneg_left hle zero_le
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    refine ⟨⟨ϖ.1 ^ (-((k : ℤ))) * a.1, hq⟩, Subtype.ext ?_⟩
    change ϖ.1 ^ k * (ϖ.1 ^ (-((k : ℤ))) * a.1) = a.1
    rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, one_mul]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
