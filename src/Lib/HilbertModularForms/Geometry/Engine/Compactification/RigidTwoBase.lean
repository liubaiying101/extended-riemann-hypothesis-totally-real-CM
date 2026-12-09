module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLattice
public import Lib.AlgebraicGeometry.Degeneration.ThetaValuation
public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionCharpoly
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionTriv
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Pullback
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Opposite Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section CharpolyHelpers

private lemma free_of_semilinear_equiv {R₁ R₂ M₁ M₂ : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] [Module.Free R₁ M₁]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (hsmul : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    Module.Free R₂ M₂ := by
  let b := Module.Free.chooseBasis R₁ M₁
  have hsymm (r : R₂) (m : M₂) : eM.symm (r • m) = eR.symm r • eM.symm m :=
    eM.injective (by rw [eM.apply_symm_apply, hsmul, eR.apply_symm_apply, eM.apply_symm_apply])
  exact Module.Free.of_basis <| Module.Basis.ofRepr
    { toFun x := (b.repr (eM.symm x)).mapRange eR (map_zero eR)
      invFun v := eM (b.repr.symm (v.mapRange eR.symm (map_zero eR.symm)))
      left_inv x := by dsimp only; rw [show ((b.repr (eM.symm x)).mapRange eR (map_zero eR)).mapRange eR.symm
        (map_zero eR.symm) = b.repr (eM.symm x) by ext i; simp, LinearEquiv.symm_apply_apply, eM.apply_symm_apply]
      right_inv v := by dsimp only; rw [eM.symm_apply_apply, LinearEquiv.apply_symm_apply]; ext i; simp
      map_add' x y := by ext i; simp
      map_smul' r x := by ext i; simp [hsymm] }

lemma exists_free_affineOpen {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {d : ℕ} (hd : ∀ s, f.finrank s = d) {U₀ : S.Opens} {x : S} (hx : x ∈ U₀) :
    ∃ (W : S.Opens) (_ : IsAffineOpen W), x ∈ W ∧ W ≤ U₀ ∧
      letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := by
  obtain ⟨U, hU, hxU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hx
  let R := Γ(S, U); let B := Γ(Y, f ⁻¹ᵁ U); let : Algebra R B := (f.app U).hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app U hU)
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp (by
    rw [RingHom.algebraMap_toAlgebra, f.app_eq_appLE]; exact f.flat_appLE hU (hU.preimage f) le_rfl)
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  let p' : PrimeSpectrum R := p
  have hrank (q : PrimeSpectrum R) : Module.rankAtStalk (R := R) B q = d := by
    rw [← Scheme.Hom.finrank_SpecMap_algebraMap R B q,
      show CommRingCat.ofHom (algebraMap R B) = f.appLE U (f ⁻¹ᵁ U) le_rfl by rw [← f.app_eq_appLE]; rfl,
      ← f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU q, hd]
  obtain ⟨a, ha, _⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant B p'.asIdeal
    (fun m _ ↦ (hrank ⟨m, inferInstance⟩).trans (hrank p').symm)
  let W := S.basicOpen a; let R' := Γ(S, W); let B' := Γ(Y, f ⁻¹ᵁ W)
  have hpW : hU.fromSpec p ∈ W := by change p ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a; rwa [hU.fromSpec_preimage_basicOpen]
  let : Algebra R R' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom.toAlgebra
  let : Algebra B B' := (Y.presheaf.map (homOfLE (f.preimage_mono (S.basicOpen_le a))).op).hom.toAlgebra
  let : Algebra R' B' := (f.app W).hom.toAlgebra
  let : Algebra R B' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op ≫ f.app W).hom.toAlgebra
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r ↦
    ConcreteCategory.congr_hom (f.naturality (homOfLE (S.basicOpen_le a)).op) r
  have : IsLocalization.Away a R' := hU.isLocalization_basicOpen a
  have : IsLocalization.Away (f.app U a) B' := (hU.preimage f).isLocalization_of_eq_basicOpen (f.app U a)
    (homOfLE (f.preimage_mono (S.basicOpen_le a))) (f.preimage_basicOpen a)
  have : IsLocalizedModule (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization, show Algebra.algebraMapSubmonoid B (Submonoid.powers a) =
      Submonoid.powers (f.app U a) from Submonoid.map_powers _ a]; infer_instance
  let eR : Localization.Away a ≃ₐ[R] R' := IsLocalization.algEquiv (Submonoid.powers a) _ R'
  let eM : LocalizedModule.Away a B ≃ₗ[R] B' := IsLocalizedModule.iso (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap
  have hsmul (r : Localization.Away a) (m : LocalizedModule.Away a B) : eM (r • m) = eR r • eM m := by
    induction r using Localization.induction_on with | H xs =>
    rcases xs with ⟨x, s⟩
    rw [← IsLocalizedModule.smul_inj (IsScalarTower.toAlgHom R B B').toLinearMap s, Submonoid.smul_def, Submonoid.smul_def, ← map_smul,
      show (s : R) • (Localization.mk x s • m) = x • m by rw [← algebraMap_smul (Localization.Away a), smul_smul,
        Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, algebraMap_smul],
      map_smul, show (s : R) • (eR (Localization.mk x s) • eM m) = x • eM m by rw [← algebraMap_smul R', smul_smul, ← eR.commutes (s : R),
        ← map_mul, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, eR.commutes, algebraMap_smul]]
  exact ⟨W, hU.basicOpen a, hpW, (S.basicOpen_le a).trans hUU₀, free_of_semilinear_equiv eR.toRingEquiv eM.toAddEquiv hsmul⟩

lemma pullback_charpoly_eq {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {W : S.Opens} (hW : IsAffineOpen W)
    (hfree : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W))
    (φ : Γ(Y, f ⁻¹ᵁ W)) {A : CommRingCat.{0}} (t : Spec A ⟶ S) (htW : New.LandsIn t W) :
    letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    letI : Module.Finite Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := RingHom.finite_algebraMap.mp (f.finite_app W hW)
    letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
    ∃ (_ : Module.Free A Γ(pullback f t, ⊤)) (_ : Module.Finite A Γ(pullback f t, ⊤)),
      (Algebra.lmul A Γ(pullback f t, ⊤) ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ)).charpoly =
        (Algebra.lmul Γ(S, W) Γ(Y, f ⁻¹ᵁ W) φ).charpoly.map (New.PointFn.evalSection t htW).hom := by
  let R := Γ(S, W); let B := Γ(Y, f ⁻¹ᵁ W); let ψ := New.PointFn.evalSection t htW
  let : Algebra R B := (f.app W).hom.toAlgebra; let : Algebra R A := ψ.hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app W hW)
  let : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
  have hV : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hpb1 : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R B))) hV.fromSpec hW.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (by
      rw [show CommRingCat.ofHom (algebraMap R B) = f.appLE W (f ⁻¹ᵁ W) le_rfl by rw [← f.app_eq_appLE]; rfl]
      exact (hW.SpecMap_appLE_fromSpec f hV le_rfl).symm) (by rw [hW.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hpb : IsPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ hV.fromSpec) (pullback.fst _ _) f t := by
    have hpaste := (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).flip.paste_horiz hpb1.flip
    rwa [show Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ hW.fromSpec = t from New.PointFn.map_evalSection_fromSpec hW htW] at hpaste
  let e_sch : Spec (.of (A ⊗[R] B)) ≅ pullback f t := (pullbackSpecIso R A B).symm ≪≫ hpb.isoPullback
  have he_snd : e_sch.hom ≫ pullback.snd f t = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) := by simp [e_sch]
  have he_fst : e_sch.hom ≫ pullback.fst f t =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) ≫ hV.fromSpec := by
    simp [e_sch, pullbackSpecIso_inv_snd_assoc]
  let e_alg : Γ(pullback f t, ⊤) ≃ₐ[A] (A ⊗[R] B) :=
    AlgEquiv.ofRingEquiv (f := (Scheme.Γ.mapIso e_sch.op ≪≫ Scheme.ΓSpecIso (.of (A ⊗[R] B))).commRingCatIsoToRingEquiv) fun a ↦ by
      change ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop ≫ e_sch.hom.appTop ≫ (Scheme.ΓSpecIso (.of (A ⊗[R] B))).hom) a = _
      rw [← Scheme.Hom.comp_appTop_assoc, he_snd, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
  have he_φ : e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = (1 : A) ⊗ₜ[R] φ := by
    rw [show e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = New.PointFn.ofSection ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ)
        (.of (A ⊗[R] B)) e_sch.hom by rw [New.PointFn.ofSection_eq New.landsIn_top]; rfl,
      New.PointFn.ofSection_appLE (pullback.fst f t) hle φ New.landsIn_top, he_fst, New.PointFn.ofSection_map_fromSpec hV φ]; rfl
  have : Module.Free A Γ(pullback f t, ⊤) := Module.Free.of_equiv e_alg.symm.toLinearEquiv
  have : Module.Finite A Γ(pullback f t, ⊤) := Module.Finite.equiv e_alg.symm.toLinearEquiv
  exact ⟨‹_›, ‹_›, by rw [← algEquiv_lmul_charpoly e_alg, he_φ, lmul_baseChange_charpoly φ]; rfl⟩

lemma field_fiber_equiv_pi {K : Type} [Field K] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [IsFinite f] [Flat f]
    {J : Type*} [Fintype J] (pts : J → (Spec (.of K) ⟶ Y)) (hpts : ∀ j, pts j ≫ f = 𝟙 _)
    (hinj : Function.Injective pts) (hcard : ∀ s, f.finrank s = Fintype.card J) :
    letI : Algebra K Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
    ∃ e : Γ(Y, ⊤) ≃ₐ[K] (J → K), ∀ j s, e s j = New.PointFn.evalSection (pts j) New.landsIn_top s := by
  let : Algebra K Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have : IsAffine Y := isAffine_of_isAffineHom f
  let ev (j : J) : Γ(Y, ⊤) →ₐ[K] K :=
    { (New.PointFn.evalSection (pts j) New.landsIn_top).hom with
      commutes' c := by
        change ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ (pts j).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) c = c
        rw [← Scheme.Hom.comp_appTop_assoc, hpts j, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]; rfl }
  have hev_inj : Function.Injective ev := fun i j h ↦ hinj <|
    New.PointFn.point_eq_of_ofSection_eq (isAffineOpen_top Y) New.landsIn_top New.landsIn_top fun s ↦ by
      rw [New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_eq New.landsIn_top]; exact congrArg (fun g ↦ g s) h
  let evPi : Γ(Y, ⊤) →ₐ[K] (J → K) := AlgHom.pi ev
  have hsurj : Function.Surjective evPi := fun v ↦ by
    classical
    have hmax (j : J) : (RingHom.ker (ev j : Γ(Y, ⊤) →+* K)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap K _ c, (ev j).commutes c⟩
    have hcop : Pairwise (Function.onFun IsCoprime fun j ↦ RingHom.ker (ev j : Γ(Y, ⊤) →+* K)) :=
      fun i j hne ↦ Ideal.isCoprime_of_isMaximal fun hker ↦ hne <| hev_inj <| AlgHom.ext fun x ↦ by
        dsimp only at hker
        have hmem : x - algebraMap K Γ(Y, ⊤) (ev i x) ∈ RingHom.ker (ev j : Γ(Y, ⊤) →+* K) := by
          rw [← hker, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem.symm
    let q := Ideal.quotientInfRingEquivPiQuotient (fun j ↦ RingHom.ker (ev j : Γ(Y, ⊤) →+* K)) hcop
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.symm fun j ↦ Ideal.Quotient.mk _ (algebraMap K _ (v j)))
    refine ⟨x, funext fun j ↦ ?_⟩
    have hq : Ideal.Quotient.mk (RingHom.ker (ev j : Γ(Y, ⊤) →+* K)) x = Ideal.Quotient.mk _ (algebraMap K _ (v j)) := by
      have h1 := congrFun (q.apply_symm_apply fun j ↦ Ideal.Quotient.mk _ (algebraMap K _ (v j))) j; rwa [← hx] at h1
    have hmem := Ideal.Quotient.eq.mp hq
    rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem
  let φ : CommRingCat.of K ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hf_spec : f = Y.isoSpec.hom ≫ Spec.map φ := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hspec : Spec.map φ = Y.isoSpec.inv ≫ f := by rw [hf_spec, Iso.inv_hom_id_assoc]
  have : IsFinite (Spec.map φ) := (by rw [hspec]; infer_instance); have : Flat (Spec.map φ) := by rw [hspec]; infer_instance
  have : Module.Finite K Γ(Y, ⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp inferInstance)
  have hfin_eq : Module.finrank K Γ(Y, ⊤) = Module.finrank K (J → K) := by
    have h1 : f.finrank (IsLocalRing.closedPoint (CommRingCat.of K)) = Module.finrank K Γ(Y, ⊤) := by
      rw [hf_spec, Scheme.Hom.finrank_comp_left_of_isIso, show φ = CommRingCat.ofHom (algebraMap K Γ(Y, ⊤)) from rfl,
        Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]; rfl
    exact h1.symm.trans ((hcard (IsLocalRing.closedPoint (CommRingCat.of K))).trans (Module.finrank_pi K).symm)
  exact ⟨AlgEquiv.ofBijective evPi
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := evPi.toLinearMap) hfin_eq).mpr hsurj, hsurj⟩, fun _ _ ↦ rfl⟩

end CharpolyHelpers

section PolyannulusHelpers

lemma symmBox_covers' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (R : PolyannulusRadii g) :
    ∃ N : ℕ, 1 ≤ N ∧ R ≤ symmBox q hq0 hq1 g N := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hfor (i : Fin g) : ∃ N : ℕ, ∀ n ≥ N, q ^ (n + 1) ≤ R.ρ i ∧ R.R i ≤ q ^ (-((n + 1 : ℕ) : ℤ)) := by
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (ge_mem_nhds (R.pos i))).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (htend.eventually (ge_mem_nhds (inv_pos.mpr ((R.pos i).trans_le (R.le i))))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ (n + 1) (by omega), ?_⟩⟩
    rw [zpow_neg, zpow_natCast]; exact (le_inv_comm₀ (pow_pos hq0 (n + 1)) ((R.pos i).trans_le (R.le i))).mp (hN₂ (n + 1) (by omega))
  choose Nf hNf using hfor; refine ⟨Finset.univ.sup Nf + 1, by omega, fun i ↦ ?_⟩
  have h := hNf i (Finset.univ.sup Nf) (Finset.le_sup (Finset.mem_univ i))
  exact ⟨by change q ^ ((Finset.univ.sup Nf + 1 : ℕ) : ℤ) ≤ R.ρ i; rw [zpow_natCast]; exact h.1, by simpa [symmBox, boxRadii] using h.2⟩

lemma eval_symmSqAlgHom' {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) (x : Fin g → Kˣ)
    (hx : ∀ i, (symmBox q hq0 hq1 g N).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (symmBox q hq0 hq1 g N).R i)
    (hx2 : ∀ i, (symmBox q hq0 hq1 g (2 * N)).ρ i ≤ ‖((x i ^ 2 : Kˣ) : K)‖ ∧ ‖((x i ^ 2 : Kˣ) : K)‖ ≤ (symmBox q hq0 hq1 g (2 * N)).R i)
    (f : Polyannulus K g (symmBox q hq0 hq1 g (2 * N))) :
    Polyannulus.eval (symmBox q hq0 hq1 g N) x hx (symmSqAlgHom hq0 hq1 N f) =
      Polyannulus.eval (symmBox q hq0 hq1 g (2 * N)) (fun i ↦ x i ^ 2) hx2 f := by
  classical
  rw [Polyannulus.eval_apply, Polyannulus.eval_apply]; simp only [Algebra.algebraMap_self_apply]
  have hterm (n : Fin g → ℤ) : (symmSqAlgHom hq0 hq1 N f).coeff n * (evalChar n x).val =
      if _h : ∀ i, 2 ∣ n i then f.coeff (fun i ↦ n i / 2) * (evalChar (fun i ↦ n i / 2) (fun i ↦ x i ^ 2)).val else 0 := by
    change (if _h : ∀ i, 2 ∣ n i then f.coeff (fun i ↦ n i / 2) else 0) * (evalChar n x).val = _
    split_ifs with h
    · congr 1; exact congrArg Units.val (Units.ext <| by
        simp only [evalChar, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← zpow_natCast, ← zpow_mul]; exact congrArg ((x i : K) ^ ·) (by obtain ⟨k, hk⟩ := h i; simp [hk]))
    · exact zero_mul _
  simp_rw [hterm]
  have hinj : Function.Injective (fun m : Fin g → ℤ ↦ fun i ↦ 2 * m i) :=
    fun _ _ h ↦ funext fun i ↦ mul_left_cancel₀ (by norm_num) (congrFun h i)
  refine tsum_eq_tsum_of_ne_zero_bij (fun m i ↦ 2 * m.1 i) (fun _ _ h ↦ Subtype.ext (hinj h)) (fun n hn ↦ ?_) (fun m ↦ ?_)
  · rw [Function.mem_support] at hn; split_ifs at hn with h
    · exact ⟨⟨fun i ↦ n i / 2, fun h0 ↦ hn h0⟩, funext fun i ↦ Int.mul_ediv_cancel' (h i)⟩
    · exact absurd rfl hn
  · have hdiv_eq : (fun i ↦ 2 * m.1 i / 2) = m.1 := funext fun i ↦ Int.mul_ediv_cancel_left (m.1 i) (by norm_num)
    split_ifs with h
    · rw [hdiv_eq]
    · exact absurd (fun i ↦ ⟨m.1 i, rfl⟩) h

end PolyannulusHelpers

open scoped CategoryTheory.MonObj

section RigidTwoBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}
  (arc : RMGenericArc X w₀) {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
  {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
  {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Fintype (RMLevelIndex P e (r * r * n))]

def famProj (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁]
    [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)).left ⟶ X.A_U.left :=
  Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁) ≫ genericFibreToFamily arc eA

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma famProj_comp_hom (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁]
    [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    famProj arc eA ≫ X.A_U.hom =
      ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)).hom ≫ arcBaseMapF₁ arc E' F₁ := by
  rw [famProj, Category.assoc, (isPullback_genericFibreToFamily arc eA).w, ← Category.assoc, Limits.pullback.condition, Category.assoc]; rfl

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma isoAbVarBaseChangeMonHom'' (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    IsMonHom (eqToHom (abVar_baseChange_toOver_eq arc E') : (arc.abelianVariety.baseChange E').toOver ⟶
      ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj ((Over.pullback arc.genPoint).mapGrp.obj (Grp.mk X.A_U (grp := rmAbelianGrpObj X)))).X) where
  one_hom := AbelianVariety.baseChange_one arc.abelianVariety E'
  mul_hom := AbelianVariety.baseChange_mul arc.abelianVariety E'

def pushPointF₁ (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁]
    [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
    (T : Over (Spec (CommRingCat.of F₁))) :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    (T ⟶ (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) →*
      ((Over.map (arcBaseMapF₁ arc E' F₁)).obj T ⟶ X.A_U) :=
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let A_E := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let G0 : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩
  let G1 := (Over.pullback arc.genPoint).mapGrp.obj G0
  let s1 := Spec.algebraMap arc.E E'
  let s2 := Spec.algebraMap E' F₁
  let G2 := (Over.pullback s2).mapGrp.obj { X := A_E, grp := Functor.grpObjObj }
  let iso1 : (arc.abelianVariety.baseChange E').toOver ⟶ ((Over.pullback s1).mapGrp.obj G1).X := eqToHom (abVar_baseChange_toOver_eq arc E')
  have : IsMonHom iso1 := isoAbVarBaseChangeMonHom'' arc E'
  let qF := TauCeti.GroupScheme.baseChangePointMulEquiv s2 { X := A_E, grp := Functor.grpObjObj } T
  let qE := TauCeti.GroupScheme.baseChangePointMulEquiv s1 G1 ((Over.map s2).obj T)
  let qU := TauCeti.GroupScheme.baseChangePointMulEquiv arc.genPoint G0 ((Over.map s1).obj ((Over.map s2).obj T))
  let eT : (Over.map (arcBaseMapF₁ arc E' F₁)).obj T ⟶ (Over.map arc.genPoint).obj ((Over.map s1).obj ((Over.map s2).obj T)) :=
    Over.homMk (𝟙 T.left) (by dsimp; rw [Category.id_comp, arcBaseMapF₁, arcBaseMapE', Category.assoc, Category.assoc])
  let post : ((Over.map s2).obj T ⟶ A_E) →* ((Over.map s2).obj T ⟶ ((Over.pullback s1).mapGrp.obj G1).X) :=
    { toFun z := z ≫ eA.hom ≫ iso1
      map_one' := by simp only [Hom.one_def, Category.assoc, IsMonHom.one_hom]
      map_mul' x y := by
        rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom (eA.hom ≫ iso1), ← Category.assoc,
          show lift x y ≫ ((eA.hom ≫ iso1) ⊗ₘ (eA.hom ≫ iso1)) = lift (x ≫ eA.hom ≫ iso1) (y ≫ eA.hom ≫ iso1) by ext <;> simp] }
  let _ : One (T ⟶ G2.X) := MulOneClass.toOne
  let _ : One (T ⟶ (Over.pullback s2).obj A_E) := MulOneClass.toOne
  let φ : (T ⟶ G2.X) →* ((Over.map (arcBaseMapF₁ arc E' F₁)).obj T ⟶ X.A_U) :=
    { toFun z := eT ≫ qU (qE (post (qF z)))
      map_one' := by rw [qF.map_one, post.map_one, qE.map_one, qU.map_one, MonObj.comp_one]
      map_mul' x y := by rw [qF.map_mul, post.map_mul, qE.map_mul, qU.map_mul, MonObj.comp_mul] }
  { toFun z := φ z
    map_one' := φ.map_one
    map_mul' x y := φ.map_mul x y }

omit [IsDomain V'] [IsDiscreteValuationRing V'] [IsFractionRing V' E'] [IsUltrametricDist F₁]
  [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Fintype (RMLevelIndex P e (r * r * n))] in
lemma pushPointF₁_apply_left (T : Over (Spec (CommRingCat.of F₁)))
    (z : T ⟶ (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) :
    (pushPointF₁ arc eA T z).left = z.left ≫ famProj arc eA (F₁ := F₁) := by
  let _ : GrpObj X.A_U := rmAbelianGrpObj X; let A_E := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let G0 : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩; let G1 := (Over.pullback arc.genPoint).mapGrp.obj G0
  let s1 := Spec.algebraMap arc.E E'; let s2 := Spec.algebraMap E' F₁
  let iso1 : (arc.abelianVariety.baseChange E').toOver ⟶ ((Over.pullback s1).mapGrp.obj G1).X := eqToHom (abVar_baseChange_toOver_eq arc E')
  have : IsMonHom iso1 := isoAbVarBaseChangeMonHom'' arc E'
  have h1 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left arc.genPoint G0 ((Over.map s1).obj ((Over.map s2).obj T))
    (TauCeti.GroupScheme.baseChangePointMulEquiv s1 G1 ((Over.map s2).obj T)
      ((TauCeti.GroupScheme.baseChangePointMulEquiv s2 { X := A_E, grp := Functor.grpObjObj } T z) ≫ eA.hom ≫ iso1))
  have h2 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left s1 G1 ((Over.map s2).obj T)
    ((TauCeti.GroupScheme.baseChangePointMulEquiv s2 { X := A_E, grp := Functor.grpObjObj } T z) ≫ eA.hom ≫ iso1)
  have h3 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left s2 { X := A_E, grp := Functor.grpObjObj } T z
  refine (Category.id_comp _).trans (h1.trans ((congrArg (· ≫ _) (h2.trans (by rw [Over.comp_left, Over.comp_left, h3]))).trans ?_))
  simp only [famProj, genericFibreToFamily]; rfl

omit [IsDomain V'] [IsDiscreteValuationRing V'] [IsFractionRing V' E'] [IsUltrametricDist F₁]
  [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Fintype (RMLevelIndex P e (r * r * n))] in
lemma famProj_comp_injective {T : Over (Spec (CommRingCat.of F₁))}
    {z₁ z₂ : T ⟶ (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)}
    (h : z₁.left ≫ famProj arc eA (F₁ := F₁) = z₂.left ≫ famProj arc eA (F₁ := F₁)) : z₁ = z₂ := by
  let _ : GrpObj X.A_U := rmAbelianGrpObj X; let A_E := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let G0 : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩; let G1 := (Over.pullback arc.genPoint).mapGrp.obj G0
  let s1 := Spec.algebraMap arc.E E'; let s2 := Spec.algebraMap E' F₁
  let h_eq : (arc.abelianVariety.baseChange E').toOver = ((Over.pullback s1).mapGrp.obj G1).X := abVar_baseChange_toOver_eq arc E'
  let iso1 := eqToHom h_eq
  have : IsMonHom iso1 := isoAbVarBaseChangeMonHom'' arc E'
  have : IsIso (eA.hom ≫ iso1) := inferInstance
  have hP : pushPointF₁ arc eA T z₁ = pushPointF₁ arc eA T z₂ := Over.OverMorphism.ext (by rw [pushPointF₁_apply_left, pushPointF₁_apply_left, h])
  dsimp only [pushPointF₁, MonoidHom.coe_mk, OneHom.coe_mk] at hP
  let eT : (Over.map (arcBaseMapF₁ arc E' F₁)).obj T ⟶ (Over.map arc.genPoint).obj ((Over.map s1).obj ((Over.map s2).obj T)) :=
    Over.homMk (𝟙 T.left) (by dsimp; rw [Category.id_comp, arcBaseMapF₁, arcBaseMapE', Category.assoc, Category.assoc])
  have : IsIso eT := ⟨Over.homMk (𝟙 T.left) (by dsimp [eT]; rw [Category.id_comp, arcBaseMapF₁, arcBaseMapE', Category.assoc, Category.assoc]),
    Over.OverMorphism.ext (Category.id_comp _), Over.OverMorphism.ext (Category.id_comp _)⟩
  have h1 := (TauCeti.GroupScheme.baseChangePointMulEquiv arc.genPoint G0 _).injective ((cancel_epi eT).1 hP)
  have h2 := (TauCeti.GroupScheme.baseChangePointMulEquiv s1 G1 _).injective h1
  exact (TauCeti.GroupScheme.baseChangePointMulEquiv s2 { X := A_E, grp := Functor.grpObjObj } T).injective ((cancel_mono (eA.hom ≫ iso1)).1 h2)

lemma u_F₁_one_left
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜 (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁) :
    (w.u_F₁ 1).left ≫ famProj arc eA (F₁ := F₁) = arcBaseMapF₁ arc E' F₁ ≫ (X.σ 0).left := by
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  let _ : One (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) := MulOneClass.toOne
  let _ : One (𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁) := MulOneClass.toOne
  rw [w.u_F₁.map_one, ← pushPointF₁_apply_left arc eA (𝟙_ _) 1, map_one]
  have h0 : (X.σ 0 : 𝟙_ _ ⟶ X.A_U) = η[X.A_U] := (AddMonoidHom.mk' X.σ X.σ_add).map_zero
  have h1 : (1 : (Over.map (arcBaseMapF₁ arc E' F₁)).obj (𝟙_ _) ⟶ X.A_U) =
      toUnit ((Over.map (arcBaseMapF₁ arc E' F₁)).obj (𝟙_ _)) ≫ X.σ 0 := by rw [Hom.one_def, h0]
  rw [h1]; rfl

lemma L0_isHomogeneousCoords_of_witness
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜 (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁) :
    ((levelCoordBundle C 0).pull X.U_ab.ι).IsHomogeneousCoords (arcBaseMapF₁ arc E' F₁)
      (fun j ↦ EntireLaurent.eval (L := F₁) 1 (w.F_laurent j)) := by
  rw [← X.σ_pull 0, IsHomogeneousCoords.pull_iff, ← u_F₁_one_left arc eA w]
  have hc := w.hF_coords 1; rwa [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc] at hc

theorem landsIn_levelCoordBundle_of_eval_one_ne_zero
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜 (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)
    {k : RMLevelIndex P e (r * r * n)} (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0) :
    New.LandsIn (arcBaseMapF₁ arc E' F₁) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k) :=
  ((L0_isHomogeneousCoords_of_witness arc eA w).landsIn_iff_isUnit k).mpr hk.isUnit

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmTwoTorsion_lift_pt' {Y : Over X.U_ab.toScheme}
    (w : let _ : GrpObj X.A_U := rmAbelianGrpObj X; Y ⟶ X.A_U)
    (hw : let _ : GrpObj X.A_U := rmAbelianGrpObj X; (2 : ℕ) • w = 0) :
    ∃ u : Y ⟶ (rmTwoTorsion X).toOver, u ≫ rmTwoTorsionι X = w := by
  let : GrpObj X.A_U := rmAbelianGrpObj X
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X two_ne_zero; let := flat_rmNSMulHom X two_ne_zero; let := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2)
  let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso (limit.isLimit (parallelPair f 0))
  have he_ker : e_ker.inv.hom.hom ≫ rmTwoTorsionι X = (Limits.kernel.ι f).hom.hom :=
    congrArg (fun g ↦ g.hom.hom) ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp
      (limit.isLimit (parallelPair f 0)) .zero)
  have h2 : (AbelianScheme.toOverHom (rmNSMulHom X 2) : X.A_U ⟶ X.A_U) = (2 : ℕ) • 𝟙 X.A_U :=
    (AbelianScheme.toOverHom_homMk (A := rmAbelianScheme X) (B := rmAbelianScheme X) ((2 : 𝓞 F) • 𝟙 X.A_U)
      (IsAddMonHom.zero_hom ((2 : 𝓞 F) • 𝟙 X.A_U)) (IsAddMonHom.add_hom ((2 : 𝓞 F) • 𝟙 X.A_U))).trans
      (Nat.cast_smul_eq_nsmul (𝓞 F) 2 (𝟙 X.A_U))
  let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := Over.homMk w.left w.w
  have hw' : w' ≫ f.hom.hom = toUnit Y ≫ MonObj.one := Over.OverMorphism.ext <|
    (show (w' ≫ f.hom.hom).left = (w ≫ ((2 : ℕ) • 𝟙 X.A_U)).left by
      rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom, congrArg Over.Hom.left h2]; rfl).trans <|
    congrArg Over.Hom.left (show w ≫ ((2 : ℕ) • 𝟙 X.A_U) = toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) by
      rw [AddMonObj.comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm)
  let u := TauCeti.GroupScheme.kernelLift (f := f) w' hw'
  exact ⟨u ≫ e_ker.inv.hom.hom, (Category.assoc u e_ker.inv.hom.hom (rmTwoTorsionι X)).trans <|
    (congrArg (fun k : (Limits.kernel f).X ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X ↦ u ≫ k) he_ker).trans <|
      (TauCeti.GroupScheme.kernelLift_ι w' hw').trans (Over.OverMorphism.ext rfl)⟩

end RigidTwoBase

end Lib.HilbertModularForms.Geometry.Engine
