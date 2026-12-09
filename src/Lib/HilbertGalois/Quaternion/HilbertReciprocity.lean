module

public import Lib.HilbertGalois.Quaternion.QuadraticCharacters
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.HilbertGalois.Quaternion.Existence
import Lib.HilbertGalois.Quaternion.FiniteRamification
import Lib.HilbertGalois.Quaternion.InfiniteApprox
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Hilbert reciprocity for global quaternion algebras

Re-exports `QuatAlg.finite_ramFinPlaces` (via `InfiniteApprox` → `FiniteRamification`) and proves
`QuatAlg.even_ramPlaces_card`: Hilbert reciprocity (`Even (ncard ramInfPlaces + ncard ramFinPlaces)`)
via `Lib.ClassField.Global.ArtinReciprocity` and `Lib.ClassField.Local.InvariantMap`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma even_ramPlaces_card_type {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K New.Ω] (D : QuatAlg K) :
    Even (Set.ncard D.ramInfPlaces + Set.ncard D.ramFinPlaces) := by
  classical
  let Γ := Gal(New.Ω/K)
  let a := Units.mk0 D.a D.ha
  let b := Units.mk0 D.b D.hb
  let ε : Multiplicative New.QZ := Multiplicative.ofAdd (New.QZ.ofZMod 2 1)
  have hε_ne : ε ≠ 1 := by
    change Multiplicative.ofAdd (New.QZ.ofZMod 2 1) ≠ Multiplicative.ofAdd 0
    rw [ne_eq, Multiplicative.ofAdd.injective.eq_iff, ← map_zero (New.QZ.ofZMod 2)]
    exact New.QZ.ofZMod_injective.ne (by decide)
  have hε2 : ε ^ 2 = 1 := by
    change Multiplicative.ofAdd (2 • New.QZ.ofZMod 2 1) = 1
    rw [← map_nsmul, show (2 • (1 : ZMod 2)) = 0 by decide, map_zero, ofAdd_zero]
  have h_pow_eq_one (n : ℕ) : ε ^ n = 1 ↔ Even n := by
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hε2, one_pow, one_mul, Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, hε_ne]
  have h_dichotomy {x : Multiplicative New.QZ} (hx : x ^ 2 = 1) : x = 1 ∨ x = ε := by
    obtain ⟨k, hk⟩ := New.QZ.exists_ofZMod (by rw [← _root_.toAdd_pow, hx, toAdd_one] : 2 • x.toAdd = 0)
    fin_cases k
    · exact Or.inl (Multiplicative.toAdd.injective (hk.symm.trans (map_zero (New.QZ.ofZMod 2))))
    · exact Or.inr (Multiplicative.toAdd.injective hk.symm)
  have hsq_lift (u : Kˣ) (x : TopologicalAbelianization Γ) :
      New.QZChar.abelianLift (quadChar u) x ^ 2 = 1 := by
    rw [sq, ← MonoidHom.mul_apply, ← New.abelianLift_add_eq_mul, ← two_nsmul, two_nsmul_quadChar]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [New.QZChar.abelianLift_mk]
    rfl
  have h_fin_prod :
      New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) =
        ε ^ Set.ncard D.ramFinPlaces := by
    rw [New.abelianLift_artinMap_eq_finprod]
    let f : New.FinPlace K → Multiplicative New.QZ := fun v ↦
      New.QZChar.abelianLift (quadChar a) (New.artinAt Γ v (New.ideleAt v (New.principalIdele b)))
    have hf_supp : Function.mulSupport f = D.ramFinPlaces := by
      ext v; exact (abelianLift_artinAt_quadChar_eq_one_iff D v).not
    have hf_val (v : New.FinPlace K) (hv : v ∈ D.ramFinPlaces) : f v = ε :=
      (h_dichotomy (hsq_lift a _)).resolve_left ((abelianLift_artinAt_quadChar_eq_one_iff D v).not.mpr hv)
    have hfin := D.finite_ramFinPlaces
    rw [finprod_eq_prod_of_mulSupport_subset f (by rw [hf_supp, Set.Finite.coe_toFinset hfin]),
      Finset.prod_congr rfl fun v hv ↦ hf_val v (hfin.mem_toFinset.mp hv), Finset.prod_const,
      Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨u, hu⟩ := exists_unit_sign_iff D.ramInfPlaces
  let D₁ : QuatAlg K := ⟨D.a, D.b * u, D.ha, mul_ne_zero D.hb u.ne_zero⟩
  have hinf₁ : D₁.ramInfPlaces = ∅ := Set.eq_empty_of_forall_notMem fun τ hτ ↦ by
    rw [QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, D₁.isSplitAtInfPlace_iff, not_or, map_mul] at hτ
    have ha_neg : realEmb τ D.a < 0 := lt_of_le_of_ne (not_lt.mp hτ.1) ((map_ne_zero _).mpr D.ha)
    rcases lt_or_gt_of_ne ((map_ne_zero (realEmb τ)).mpr D.hb) with hb_neg | hb_pos
    · have hmem : τ ∈ D.ramInfPlaces := by
        rw [QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, D.isSplitAtInfPlace_iff, not_or]
        exact ⟨ha_neg.not_gt, hb_neg.not_gt⟩
      exact hτ.2 (mul_pos_of_neg_of_neg hb_neg ((hu τ).mpr hmem))
    · have hnot : τ ∉ D.ramInfPlaces := by
        rw [QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, D.isSplitAtInfPlace_iff]
        exact not_not.mpr (Or.inr hb_pos)
      have hu_pos : 0 < realEmb τ u :=
        lt_of_le_of_ne (not_lt.mp ((hu τ).not.mpr hnot)) ((map_ne_zero _).mpr u.ne_zero).symm
      exact hτ.2 (mul_pos hb_pos hu_pos)
  let D₂ : QuatAlg K := ⟨-D.a, u, neg_ne_zero.mpr D.ha, u.ne_zero⟩
  have hinf₂ : D₂.ramInfPlaces = ∅ := Set.eq_empty_of_forall_notMem fun τ hτ ↦ by
    rw [QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, D₂.isSplitAtInfPlace_iff, not_or, map_neg] at hτ
    have ha_pos : 0 < realEmb τ D.a :=
      lt_of_le_of_ne (neg_nonpos.mp (not_lt.mp hτ.1)) ((map_ne_zero _).mpr D.ha).symm
    have hnot : τ ∉ D.ramInfPlaces := by
      rw [QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, D.isSplitAtInfPlace_iff]
      exact not_not.mpr (Or.inl ha_pos)
    exact hτ.2 (lt_of_le_of_ne (not_lt.mp ((hu τ).not.mpr hnot)) ((map_ne_zero _).mpr u.ne_zero).symm)
  have h1 := abelianLift_artinMap_quadChar_eq_one_of_ramInfPlaces_empty D₁ hinf₁
  have h2 := abelianLift_artinMap_quadChar_eq_one_of_ramInfPlaces_empty D₂ hinf₂
  have h_b_u : New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) =
      New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) := by
    have h1' : New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele (b * u))) = 1 := by
      simpa [D₁, a, b] using h1
    rw [map_mul, map_mul, map_mul] at h1'
    calc New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b))
        = New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) * 1 := (mul_one _).symm
      _ = New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) *
            (New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) *
              New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u))) := by
            rw [← sq, hsq_lift a _]
      _ = (New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) *
              New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u))) *
            New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) :=
            (mul_assoc _ _ _).symm
      _ = New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) := by
            rw [h1', one_mul]
  have h_a_neg1 : New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) =
      New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) := by
    have h2' : New.QZChar.abelianLift (quadChar (-1 * a)) (New.artinMap Γ (New.principalIdele u)) = 1 := by
      rw [show (-1 * a : Kˣ) = Units.mk0 D₂.a D₂.ha from Units.ext (by simp [D₂, a]),
        show u = Units.mk0 D₂.b D₂.hb from Units.ext rfl]
      exact h2
    rw [quadChar_mul, New.abelianLift_add_eq_mul, MonoidHom.mul_apply] at h2'
    calc New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u))
        = 1 * New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) := (one_mul _).symm
      _ = (New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) *
              New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u))) *
            New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u)) := by
            rw [← sq, hsq_lift (-1) _]
      _ = New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) *
            (New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) *
              New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele u))) :=
            mul_assoc _ _ _
      _ = New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) := by
            rw [h2', mul_one]
  have h_conj : ∀ c : Γ, New.IsComplexConj c → (quadChar (-1)).val c ≠ 0 := by
    rintro c ⟨j, hj⟩ hc
    let αi := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω (-1 : Kˣ)) two_pos).choose
    have hαi : αi ^ 2 = algebraMap K New.Ω (-1 : Kˣ) :=
      (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω (-1 : Kˣ)) two_pos).choose_spec
    rw [quadChar_apply_eq_zero_iff (-1) hαi] at hc
    have hsq : j αi ^ 2 = -1 := by simpa using congrArg j hαi
    have hre : (j αi).re = 0 := by
      have := congrArg Complex.re hsq
      simp [sq, Complex.mul_re] at this
      have hsub : (j αi).re * (j αi).re = (j αi).im * (j αi).im - 1 := by linarith
      have him2 : (j αi).im = 0 ∨ (j αi).re = 0 := by
        have := congrArg Complex.im hsq
        simp [sq, Complex.mul_im] at this
        exact mul_eq_zero.mp (by linarith : (j αi).im * (j αi).re = 0)
      rcases him2 with him0 | hre0
      · exfalso; rw [him0] at hsub; nlinarith [sq_nonneg (j αi).re]
      · exact hre0
    have h_eq : j (c • αi) = j αi := congrArg j hc
    rw [hj, (Complex.ext (by simp [hre]) (by simp) : star (j αi) = -j αi)] at h_eq
    exact (fun h0 ↦ by simp [h0] at hsq)
      ((mul_eq_zero.mp (by linear_combination -h_eq : (2 : ℂ) * j αi = 0)).resolve_left two_ne_zero)
  have h_inf_eq : New.QZChar.abelianLift (quadChar (-1)) (New.artinMap Γ (New.principalIdele u)) =
      ε ^ Set.ncard D.ramInfPlaces := by
    have hiff := New.abelianLift_artinMap_principalIdele_eq_one_iff h_conj u
    let S := (Set.toFinite D.ramInfPlaces).toFinset
    have hS_card : S.card = Set.ncard D.ramInfPlaces := (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    have hnorm_prod : (Algebra.norm ℚ (u : K) : ℝ) = ∏ τ : InfinitePlace K, realEmb τ u := by
      let eAlg : (K →ₐ[ℚ] ℂ) ≃ InfinitePlace K :=
        { toFun := fun φ ↦ InfinitePlace.mk φ.toRingHom
          invFun := fun τ ↦ RingHom.toRatAlgHom (Complex.ofRealHom.comp (realEmb τ))
          left_inv := fun φ ↦ AlgHom.ext fun x ↦ by
            have hre := IsTotallyReal.complexEmbedding_isReal φ.toRingHom
            dsimp only
            rw [RingHom.toRatAlgHom_apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
              realEmb, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hre]
            rfl
          right_inv := fun τ ↦ by
            dsimp only; rw [← InfinitePlace.mk_embedding τ]; congr 1; ext z; simp [realEmb] }
      have hℂ : ((Algebra.norm ℚ (u : K) : ℝ) : ℂ) = ∏ τ : InfinitePlace K, (realEmb τ u : ℂ) := by
        have h1 : ((Algebra.norm ℚ (u : K) : ℝ) : ℂ) = ∏ φ : K →ₐ[ℚ] ℂ, φ (u : K) := by
          change algebraMap ℚ ℂ (Algebra.norm ℚ (u : K)) = _
          exact Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) (u : K)
        rw [h1]
        exact Fintype.prod_equiv eAlg (fun φ ↦ φ (u : K)) (fun τ ↦ (realEmb τ u : ℂ)) fun φ ↦ by
          have hre := IsTotallyReal.complexEmbedding_isReal φ.toRingHom
          change φ.toRingHom ↑u = ((realEmb (InfinitePlace.mk φ.toRingHom) ↑u : ℝ) : ℂ)
          rw [realEmb, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hre]
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hℂ)
    have hprod_pos : 0 < (-1 : ℝ) ^ S.card * (Algebra.norm ℚ (u : K) : ℝ) := by
      rw [hnorm_prod]
      have h1 : (-1 : ℝ) ^ S.card = ∏ τ : InfinitePlace K, if τ ∈ S then (-1 : ℝ) else 1 := by
        simp [Finset.univ_inter]
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun τ _ ↦ ?_
      by_cases hτ : τ ∈ S <;> simp only [hτ, ↓reduceIte]
      · simpa using neg_pos.mpr ((hu τ).mpr (by simpa [S] using hτ))
      · have hnot : τ ∉ D.ramInfPlaces := by simpa [S] using hτ
        simpa using lt_of_le_of_ne (not_lt.mp ((hu τ).not.mpr hnot)) ((map_ne_zero _).mpr u.ne_zero).symm
    have hnorm_pos : 0 < Algebra.norm ℚ (u : K) ↔ Even (Set.ncard D.ramInfPlaces) := by
      rw [← Rat.cast_pos (K := ℝ), ← hS_card]
      rcases Nat.even_or_odd S.card with hev | ⟨k, hk⟩
      · simp [hev, Even.neg_one_pow hev] at hprod_pos ⊢; exact hprod_pos
      · have hodd : ¬ Even S.card := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
        have hm1 : (-1 : ℝ) ^ S.card = -1 := by simp [hk, pow_add, pow_mul]
        rw [hm1] at hprod_pos
        simp only [hodd, iff_false, not_lt]
        linarith
    rcases h_dichotomy (hsq_lift (-1) _) with h1' | hε'
    · rw [h1', (h_pow_eq_one _).mpr (hnorm_pos.mp (hiff.mp h1'))]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (hnorm_pos.not.mp (hiff.not.mp (hε' ▸ hε_ne)))
      rw [hε', hk, pow_add, pow_mul, hε2, one_pow, one_mul, pow_one]
  exact (h_pow_eq_one _).mp (by
    rw [pow_add, ← h_inf_eq, ← h_a_neg1, ← h_b_u, h_fin_prod, ← pow_add, ← two_mul, pow_mul, hε2,
      one_pow])

private lemma mem_comap_asIdeal_iff {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (w : New.FinPlace B) (x : 𝓞 A) :
    x ∈ (w.comap f).asIdeal ↔ ∃ y ∈ w.asIdeal, (y : B) = f (x : A) := by
  let : Algebra A B := f.toAlgebra
  change x ∈ (w.under (𝓞 A)).asIdeal ↔ _
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_under]
  have hcoe : ((algebraMap (𝓞 A) (𝓞 B) x : 𝓞 B) : B) = f (x : A) := by
    change algebraMap (𝓞 B) B (algebraMap (𝓞 A) (𝓞 B) x) = algebraMap A B (algebraMap (𝓞 A) A x)
    rw [← IsScalarTower.algebraMap_apply (𝓞 A) (𝓞 B) B x,
      IsScalarTower.algebraMap_apply (𝓞 A) A B x]
  refine ⟨fun h ↦ ⟨algebraMap (𝓞 A) (𝓞 B) x, h, hcoe⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  convert hy; ext; exact hcoe.trans hyx.symm

private lemma finPlace_comap_symm {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃+* B) (w : New.FinPlace B) :
    (w.comap e.toRingHom).comap e.symm.toRingHom = w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [mem_comap_asIdeal_iff]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rw [mem_comap_asIdeal_iff] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    convert hy; ext
    calc (x : B) = e (e.symm (x : B)) := (e.apply_symm_apply _).symm
      _ = e (z : A) := congrArg e (hzx.symm.trans rfl)
      _ = (y : B) := hyz.symm
  · intro hx
    let : Algebra B A := e.symm.toRingHom.toAlgebra
    have hz : ((algebraMap (𝓞 B) (𝓞 A) x : 𝓞 A) : A) = e.symm (x : B) := by
      change algebraMap (𝓞 A) A (algebraMap (𝓞 B) (𝓞 A) x) = algebraMap B A (algebraMap (𝓞 B) B x)
      rw [← IsScalarTower.algebraMap_apply (𝓞 B) (𝓞 A) A x,
        IsScalarTower.algebraMap_apply (𝓞 B) B A x]
    refine ⟨algebraMap (𝓞 B) (𝓞 A) x, ?_, hz⟩
    rw [mem_comap_asIdeal_iff]
    exact ⟨x, hx, by rw [hz]; exact (e.apply_symm_apply _).symm⟩

/-- Hilbert reciprocity for global quaternion algebras over a totally real field: the total number
of ramified places (infinite and finite) is even. -/
theorem QuatAlg.even_ramPlaces_card [NumberField.IsTotallyReal F] (D : QuatAlg F) :
    Even (Set.ncard D.ramInfPlaces + Set.ncard D.ramFinPlaces) := by
  let φ : F →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let K := φ.fieldRange
  let e : F ≃+* K := φ.equivFieldRange.toRingEquiv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : Module.Finite ℚ K := Module.Finite.equiv φ.equivFieldRange.toLinearEquiv
  have : NumberField K := {}
  have : NumberField.IsTotallyReal K := NumberField.IsTotallyReal.ofRingEquiv e
  let D₀ : QuatAlg K := ⟨e D.a, e D.b, e.map_ne_zero_iff.mpr D.ha, e.map_ne_zero_iff.mpr D.hb⟩
  have hev := even_ramPlaces_card_type D₀
  have hinf_eq : Set.ncard D.ramInfPlaces = Set.ncard D₀.ramInfPlaces := by
    let ψ : InfinitePlace F ≃ InfinitePlace K :=
      { toFun := fun τ ↦ τ.comap e.symm.toRingHom
        invFun := fun σ ↦ σ.comap e.toRingHom
        left_inv := fun τ ↦ by dsimp only; rw [← InfinitePlace.comap_comp]; simp [InfinitePlace.comap_id]
        right_inv := fun σ ↦ by dsimp only; rw [← InfinitePlace.comap_comp]; simp [InfinitePlace.comap_id] }
    have hsplit (σ : InfinitePlace K) :
        D.IsSplitAtInfPlace (ψ.symm σ) ↔ D₀.IsSplitAtInfPlace σ := by
      have hreal (x : F) : realEmb (ψ.symm σ) x = realEmb σ (e x) := by
        have hmk : InfinitePlace.mk (Complex.ofRealHom.comp (realEmb σ)) = σ := by
          rw [← InfinitePlace.mk_embedding σ]; congr 1; ext z; simp [realEmb]
        have hcom : ψ.symm σ =
            InfinitePlace.mk (Complex.ofRealHom.comp ((realEmb σ).comp e.toRingHom)) := by
          change σ.comap e.toRingHom = _
          conv_lhs => rw [← hmk, InfinitePlace.comap_mk]
          rfl
        have hre := congrArg Complex.re (RingHom.congr_fun
          (InfinitePlace.embedding_mk_eq_of_isReal (by ext; simp :
            ComplexEmbedding.IsReal (Complex.ofRealHom.comp ((realEmb σ).comp e.toRingHom)))) x)
        rw [← hcom, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal (ψ.symm σ)) x] at hre
        exact (Complex.ofReal_re _).symm.trans (hre.trans (Complex.ofReal_re _))
      simp only [QuatAlg.isSplitAtInfPlace_iff, hreal, D₀]
    have himg : D.ramInfPlaces = ψ.symm '' D₀.ramInfPlaces := by
      ext τ; constructor
      · intro h; refine ⟨ψ τ, ?_, ψ.left_inv τ⟩
        simpa [QuatAlg.ramInfPlaces, ← hsplit (ψ τ), ψ.left_inv τ] using h
      · rintro ⟨σ, hσ, rfl⟩; simpa [QuatAlg.ramInfPlaces, hsplit σ] using hσ
    rw [himg, Set.ncard_image_of_injective _ ψ.symm.injective]
  have hfin_eq : Set.ncard D.ramFinPlaces = Set.ncard D₀.ramFinPlaces := by
    let χ : New.FinPlace F ≃ New.FinPlace K :=
      { toFun := fun v ↦ New.FinPlace.comap e.symm.toRingHom v
        invFun := fun w ↦ New.FinPlace.comap e.toRingHom w
        left_inv := fun v ↦ finPlace_comap_symm e.symm v
        right_inv := fun w ↦ finPlace_comap_symm e w }
    have hsplit (w : New.FinPlace K) :
        D.IsSplitAtFinPlace (χ.symm w) ↔ D₀.IsSplitAtFinPlace w := by
      rw [D.isSplitAtFinPlace_iff, D₀.isSplitAtFinPlace_iff]
      constructor
      · rintro ⟨x, y, hxy⟩
        let f : New.LocField (χ.symm w) →+* New.LocField w := New.locMap e.toRingHom rfl
        refine ⟨f x, f y, ?_⟩
        calc algebraMap K (New.LocField w) D₀.a * (f x) ^ 2 +
              algebraMap K (New.LocField w) D₀.b * (f y) ^ 2
            = f (algebraMap F (New.LocField (χ.symm w)) D.a * x ^ 2 +
                algebraMap F (New.LocField (χ.symm w)) D.b * y ^ 2) := by
              simp [f, D₀, New.locMap_algebraMap]
          _ = 1 := by rw [hxy, map_one]
      · rintro ⟨x, y, hxy⟩
        let g : New.LocField w →+* New.LocField (χ.symm w) :=
          New.locMap e.symm.toRingHom (by dsimp [χ]; exact finPlace_comap_symm e w)
        refine ⟨g x, g y, ?_⟩
        calc algebraMap F (New.LocField (χ.symm w)) D.a * (g x) ^ 2 +
              algebraMap F (New.LocField (χ.symm w)) D.b * (g y) ^ 2
            = g (algebraMap K (New.LocField w) D₀.a * x ^ 2 +
                algebraMap K (New.LocField w) D₀.b * y ^ 2) := by
              simp [g, D₀, New.locMap_algebraMap]
          _ = 1 := by rw [hxy, map_one]
    have himg : D.ramFinPlaces = χ.symm '' D₀.ramFinPlaces := by
      ext v; constructor
      · intro h; refine ⟨χ v, ?_, χ.left_inv v⟩
        simpa [QuatAlg.ramFinPlaces, ← hsplit (χ v), χ.left_inv v] using h
      · rintro ⟨w, hw, rfl⟩; simpa [QuatAlg.ramFinPlaces, hsplit w] using hw
    rw [himg, Set.ncard_image_of_injective _ χ.symm.injective]
  rwa [hinf_eq, hfin_eq]

end Lib.HilbertGalois
