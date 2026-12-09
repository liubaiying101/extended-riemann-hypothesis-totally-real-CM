module

public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurve
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Veronese
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth

/-!
# Projection Finiteness, Locally Noetherian Curves, and Pullback Line Bundle Bridge (`g = 1`)

Proves:
1. `IsLocallyNoetherian (yZero B hmN)` and `IsLocallyNoetherian (yMid B hmN)`.
2. `isFinite_yMidProj : IsFinite (yMidProj B hmN)`.
3. `projToVeronese_eq_veroneseIso_inv_comp_map` and the pullback line-bundle isomorphism
   `(InvertibleSheaf.pullback (yMidProj B hmN)).obj (ℒ_mid B hmN) ≅`
   `(InvertibleSheaf.pullback (yZeroProj B hmN)).obj (𝒪_proj1 B (vgMid B N).D)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra TauCeti.InvariantQuotient
  TauCeti.MvPolynomial TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section NoetherianAndFinite

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

attribute [local instance] MvPolynomial.gradedAlgebra

instance isLocallyNoetherian_specRLoc (B : RLocCyclotomicBridge p hm hcop E) :
    IsLocallyNoetherian (Spec (.of B.RLoc)) :=
  have _ : IsNoetherianRing B.RLoc := inferInstance; inferInstance

instance isLocallyNoetherian_yZero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsLocallyNoetherian (yZero B hmN) := by
  have _ : IsProper (projectiveLine B.RLoc ↘ Spec (.of B.RLoc)) := inferInstance
  have _ : LocallyOfFiniteType (projectiveLine B.RLoc ↘ Spec (.of B.RLoc)) := inferInstance
  have _ : LocallyOfFiniteType (yZeroProj B hmN) := inferInstance
  have _ : LocallyOfFiniteType (yZero B hmN ↘ Spec (.of B.RLoc)) := by rw [← yZeroProj_over B hmN]; infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (yZero B hmN ↘ Spec (.of B.RLoc))

instance isLocallyNoetherian_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsLocallyNoetherian (yMid B hmN) := by
  have _ : IsProper (yMid B hmN ↘ Spec (.of B.RLoc)) := isProper_yMid B hmN
  have _ : LocallyOfFiniteType (yMid B hmN ↘ Spec (.of B.RLoc)) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (yMid B hmN ↘ Spec (.of B.RLoc))

theorem yZeroAut_over (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (g : (ZMod N)ˣ) :
    (yZeroAut B hmN g).asIso.hom ≫ (yZero B hmN ↘ Spec (.of B.RLoc)) =
      (yZero B hmN ↘ Spec (.of B.RLoc)) := by
  rw [← yZeroProj_over B hmN, ← Category.assoc, yZeroAut_comp_yZeroProj]

instance isFinite_yMidProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsFinite (yMidProj B hmN) := by
  refine (projection_iff (hasInvariantAffineCover_yZero B hmN) (P := @IsFinite)).mpr fun U ↦ ?_
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) U.property.2
  let fBase : B.RLoc →+* Γ(yZero B hmN, U.val) :=
    ((yZero B hmN ↘ Spec (.of B.RLoc)).appLE ⊤ U.val le_top).hom.comp
      (Scheme.ΓSpecIso (.of B.RLoc)).inv.hom
  let _ : Algebra B.RLoc Γ(yZero B hmN, U.val) := fBase.toAlgebra
  have hinv (g : (ZMod N)ˣ) (r : B.RLoc) : g • algebraMap B.RLoc Γ(yZero B hmN, U.val) r =
      algebraMap B.RLoc Γ(yZero B hmN, U.val) r := by
    have h1 := Scheme.appLE_apply_eq_inv_smul U.property.2 g⁻¹
      (algebraMap B.RLoc Γ(yZero B hmN, U.val) r)
    rw [inv_inv] at h1
    rw [← h1]
    have hcomp : (yZero B hmN ↘ Spec (.of B.RLoc)).appTop ≫
        (yZeroAut B hmN g⁻¹).asIso.hom.appLE ⊤ U.val le_top =
        ((yZeroAut B hmN g⁻¹).asIso.hom ≫ (yZero B hmN ↘ Spec (.of B.RLoc))).appLE ⊤ U.val
          le_top := (Scheme.Hom.comp_appLE _ _ ⊤ U.val le_top).symm
    have h2 := congrArg (· ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)) hcomp
    simp only [yZeroAut_over, ConcreteCategory.comp_apply] at h2
    change ((yZeroAut B hmN g⁻¹).asIso.hom.appLE U.val U.val (U.property.2.preimage_eq g⁻¹).ge)
      (((yZero B hmN ↘ Spec (.of B.RLoc)).appLE ⊤ U.val le_top)
        ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)) = _
    rw [show (yZero B hmN ↘ Spec (.of B.RLoc)).appLE ⊤ U.val le_top =
        (yZero B hmN ↘ Spec (.of B.RLoc)).appTop ≫ (yZero B hmN).presheaf.map (homOfLE le_top).op by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; exact (Scheme.Hom.appLE_map _ _ _).symm,
      ConcreteCategory.comp_apply]
    change ((yZero B hmN).presheaf.map (homOfLE le_top).op ≫ (yZeroAut B hmN g⁻¹).asIso.hom.appLE
      U.val U.val (U.property.2.preimage_eq g⁻¹).ge) _ = _
    rw [Scheme.Hom.map_appLE, h2]; rfl
  have _ : SMulCommClass (ZMod N)ˣ B.RLoc Γ(yZero B hmN, U.val) :=
    ⟨fun g r x ↦ by simp only [Algebra.smul_def, smul_mul', hinv g r]⟩
  have _ : IsProper (projectiveLine B.RLoc ↘ Spec (.of B.RLoc)) := inferInstance
  have _ : LocallyOfFiniteType (projectiveLine B.RLoc ↘ Spec (.of B.RLoc)) := inferInstance
  have _ : LocallyOfFiniteType (yZeroProj B hmN) := inferInstance
  have _ : LocallyOfFiniteType (yZero B hmN ↘ Spec (.of B.RLoc)) := by
    rw [← yZeroProj_over B hmN]; infer_instance
  have hft : ((yZero B hmN ↘ Spec (.of B.RLoc)).appLE ⊤ U.val le_top).hom.FiniteType :=
    (yZero B hmN ↘ Spec (.of B.RLoc)).finiteType_appLE (isAffineOpen_top _) U.property.1 le_top
  have hftAlg : Algebra.FiniteType B.RLoc Γ(yZero B hmN, U.val) := RingHom.finiteType_stableUnderComposition
    _ _ (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of B.RLoc)).commRingCatIsoToRingEquiv.symm.surjective) hft
  exact AffineInvariantQuotient.isFinite_projection_of_finiteType
    Γ(yZero B hmN, U.val) (ZMod N)ˣ B.RLoc

end NoetherianAndFinite

section LineBundlePullback

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

/-- `𝒪_{ℙ¹}(n)` as an `InvertibleSheaf` on `projectiveLine R`. -/
def 𝒪_proj1 (R : Type) [CommRing R] (n : ℤ) : InvertibleSheaf (projectiveLine R) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n,
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin 2 → R) n⟩

def vgGenVeronese (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ) [NeZero N]
    (t : (vgMid B N).T) :
    veronese (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D :=
  ⟨((vgMid B N).gens t : MvPolynomial (Fin 2) B.RLoc), mem_veronese_of_mem (k := 1)
    (by rw [mul_one]; exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr ((vgMid B N).gens t).2)⟩

def veroneseTGradedHom (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ) [NeZero N] :
    MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc →+*ᵍ
      veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D where
  toRingHom := (MvPolynomial.aeval fun t : (vgMid B N).T ↦ vgGenVeronese B N t).toRingHom
  map_mem {k q} hq := by
    classical
    have hq' : q.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hq
    clear hq
    induction hq' using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihp ihq => rw [map_add]; exact Submodule.add_mem _ ihp ihq
    | monomial d r hd =>
      have hr' : ∑ i ∈ d.support, d i = k := by
        simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using hd
      change (MvPolynomial.aeval (vgGenVeronese B N)) (MvPolynomial.monomial d r) ∈
        veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D k
      rw [MvPolynomial.aeval_monomial, Finsupp.prod, ← Algebra.smul_def]
      refine Submodule.smul_mem
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D k) r ?_
      rw [mem_veroneseGrading, ← hr', Finset.mul_sum]
      change (veronese (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D).val
          (∏ a ∈ d.support, vgGenVeronese B N a ^ d a) ∈ _
      rw [map_prod]
      induction d.support using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty, SetLike.GradedOne.one_mem]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine SetLike.mul_mem_graded ?_ ih
        rw [map_pow, mul_comm (vgMid B N).D (d a), ← smul_eq_mul]
        exact SetLike.pow_mem_graded (d a)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr ((vgMid B N).gens a).2)

omit [NeZero m] in
lemma irrelevant_le_map_veroneseTGradedHom (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ)
    [NeZero N] :
    have _ : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
    HomogeneousIdeal.irrelevant
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)).map
        (veroneseTGradedHom B N) := by
  classical
  have : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
  change (HomogeneousIdeal.irrelevant _).toIdeal ≤
    Ideal.map (veroneseTGradedHom B N).toRingHom (HomogeneousIdeal.irrelevant _).toIdeal
  rw [HomogeneousIdeal.toIdeal_irrelevant, HomogeneousIdeal.toIdeal_irrelevant]
  intro b hb; rw [RingHom.mem_ker, GradedRing.projZeroRingHom_apply] at hb
  let 𝒜₂ := MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc; let D := (vgMid B N).D
  have hdec : b = ∑ k ∈ (DirectSum.decompose (veroneseGrading 𝒜₂ D) b).support,
      ((DirectSum.decompose _ b k : veroneseGrading 𝒜₂ D k) : veronese 𝒜₂ D) := by
    simpa only [DirectSum.decompose_coe] using (DirectSum.sum_support_decompose _ b).symm
  rw [hdec]; refine Ideal.sum_mem _ fun k hk ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; rw [hb]; exact Ideal.zero_mem _
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let bk := ((DirectSum.decompose (veroneseGrading 𝒜₂ D) b k : _) : veronese 𝒜₂ D)
    let bkInv : invSubalgebra B.RLoc (Fin 2) (ZMod N)ˣ :=
      ⟨(bk : MvPolynomial (Fin 2) B.RLoc), fun g ↦ by
        change MvPolynomial.rename (MulAction.toPermHom _ _ g) (bk : MvPolynomial (Fin 2) B.RLoc) = _
        have hp : MulAction.toPermHom (ZMod N)ˣ (Fin 2) g = 1 := Equiv.ext fun _ ↦ rfl
        rw [hp, Equiv.Perm.coe_one, MvPolynomial.rename_id]; rfl⟩
    obtain ⟨p, hp, hpae⟩ := (vgMid B N).gradeMul_surj k hk1 bkInv
      (mul_comm D k ▸ mem_veroneseGrading.1 (DirectSum.decompose _ b k).2)
    have hp_ker : p ∈ RingHom.ker (GradedRing.projZeroRingHom
        (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)) := by
      rw [RingHom.mem_ker, GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne _ hp hk0]
    have hae_eq : ∀ q : MvPolynomial (vgMid B N).T B.RLoc,
        ((MvPolynomial.aeval (vgGenVeronese B N) q : veronese 𝒜₂ D) : MvPolynomial (Fin 2) B.RLoc) =
        ((MvPolynomial.aeval (fun t : (vgMid B N).T ↦
          ((vgMid B N).gens t : invSubalgebra B.RLoc (Fin 2) (ZMod N)ˣ)) q :
          invSubalgebra B.RLoc (Fin 2) (ZMod N)ˣ) : MvPolynomial (Fin 2) B.RLoc) := by
      intro q; induction q using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq]
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Subalgebra.coe_add, ih₁, ih₂]
      | mul_X p₁ t ih => simp only [map_mul, MvPolynomial.aeval_X, Subalgebra.coe_mul, ih]; rfl
    have hmap : (veroneseTGradedHom B N).toRingHom p = bk := by
      apply Subtype.ext
      change ((MvPolynomial.aeval (vgGenVeronese B N) p : veronese 𝒜₂ D) :
        MvPolynomial (Fin 2) B.RLoc) = (bk : MvPolynomial (Fin 2) B.RLoc)
      rw [hae_eq p, hpae]
    rw [show ((DirectSum.decompose (veroneseGrading 𝒜₂ D) b k : _) : veronese 𝒜₂ D) =
      (veroneseTGradedHom B N).toRingHom p from hmap.symm]
    exact Ideal.mem_map_of_mem _ hp_ker

private lemma awayι_comp_map_of_eq {R A R' B : Type} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [CommRing R'] [CommRing B] [Algebra R' B]
    {ℬ : ℕ → Submodule R' B} [GradedAlgebra ℬ] (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) {g : B} (hg : g ∈ ℬ d) (heq : φ f = g) :
    ∃ ψ : Away 𝒜 f →+* Away ℬ g,
      Proj.awayι ℬ g hg hd ≫ Proj.map φ hφ =
        Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι 𝒜 f hf hd ∧
      ∀ (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k * d)),
        ψ (Away.mk 𝒜 hf k a ha) = Away.mk ℬ hg k (φ a) (by
          change φ.toRingHom a ∈ ℬ (k * d); exact (smul_eq_mul k d) ▸ φ.map_mem ha) := by
  subst heq
  exact ⟨Away.map φ f, Proj.awayι_comp_map φ hφ hd f hf, fun k a ha ↦ by
    apply HomogeneousLocalization.val_injective; simp only [Away.map_mk]⟩

private lemma awayι_veroneseIso_inv_of_eq {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : ℕ) [NeZero d]
    {f : veronese 𝒜 d} (hf : f ∈ veroneseGrading 𝒜 d 1)
    {g : A} (hg : g ∈ 𝒜 d) (hgd : 0 < d) (heq : (f : A) = g) :
    ∃ ψ : Away (veroneseGrading 𝒜 d) f →+* Away 𝒜 g,
      Proj.awayι 𝒜 g hg hgd ≫ (Proj.veroneseIso 𝒜 d).inv =
        Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (veroneseGrading 𝒜 d) f hf one_pos ∧
      ∀ (k : ℕ) (x : veronese 𝒜 d) (hx : x ∈ veroneseGrading 𝒜 d (k * 1)),
        ψ (Away.mk (veroneseGrading 𝒜 d) hf k x hx) =
          Away.mk 𝒜 hg k (x : A)
            (by rw [smul_eq_mul, mul_comm]; exact mem_veroneseGrading.1 (by simpa only [mul_one] using hx)) := by
  subst heq
  exact ⟨(awayVeroneseEquiv f).toRingHom,
    by simpa only [one_mul, mul_one] using Proj.awayι_veroneseIso_inv 𝒜 d hf one_pos,
    fun k x hx ↦ by
      apply HomogeneousLocalization.val_injective
      change ((awayVeroneseEquiv f) (Away.mk (veroneseGrading 𝒜 d) hf k x hx)).val = _
      rw [awayVeroneseEquiv_mk hf k x hx]
      rfl⟩

omit [NeZero m] in
theorem projToVeronese_eq_veroneseIso_inv_comp_map (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ)
    [NeZero N] :
    have _ := (vgMid B N).hD; have _ : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
    projToVeronese B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) =
      (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D).inv ≫
        Proj.map (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N) := by
  let D := (vgMid B N).D; have hD : 0 < D := (vgMid B N).hD; have : NeZero D := ⟨hD.ne'⟩
  let 𝒜₂ := MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc; let 𝒜V := veroneseGrading 𝒜₂ D
  refine (vgOpenCover B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N)).hom_ext _ _ fun (t : (vgMid B N).T) ↦ ?_
  change Proj.awayι 𝒜₂ (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t)
      (vgElem_mem _ _ _ _ t) hD ≫ projToVeronese B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) =
    Proj.awayι 𝒜₂ (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t) (vgElem_mem _ _ _ _ t) hD ≫
      (Proj.veroneseIso 𝒜₂ D).inv ≫
        Proj.map (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N)
  rw [awayι_comp_projToVeronese]
  let vt : veronese 𝒜₂ D := vgGenVeronese B N t
  have hvt : vt ∈ 𝒜V 1 := mem_veroneseGrading.2 (by
    rw [mul_one]; exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr ((vgMid B N).gens t).2)
  have hvt_eq : (veroneseTGradedHom B N) (MvPolynomial.X t) = vt := by
    apply Subtype.ext
    change ((MvPolynomial.aeval (vgGenVeronese B N) (MvPolynomial.X t) : veronese 𝒜₂ D) :
      MvPolynomial (Fin 2) B.RLoc) = (vt : MvPolynomial (Fin 2) B.RLoc)
    rw [MvPolynomial.aeval_X]
  obtain ⟨ψ₂, hver, hψ₂_mk⟩ := awayι_veroneseIso_inv_of_eq 𝒜₂ D hvt (vgElem_mem _ _ _ _ t) hD rfl
  obtain ⟨ψ₁, hmap, hψ₁_mk⟩ := awayι_comp_map_of_eq (veroneseTGradedHom B N)
    (irrelevant_le_map_veroneseTGradedHom B N) one_pos (mem_X B.RLoc t) hvt hvt_eq
  rw [← Category.assoc, hver, Category.assoc, hmap, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  refine CommRingCat.hom_ext <| RingHom.ext fun z ↦ ?_
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)
    (mem_X B.RLoc t) z
  change veroneseLift B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t (Away.mk _ (mem_X B.RLoc t) k a ha) =
    ψ₂ (ψ₁ (Away.mk _ (mem_X B.RLoc t) k a ha))
  rw [hψ₁_mk k a ha, hψ₂_mk, veroneseLift, Away.lift_mk]
  simp only [veroneseEval_self, IsUnit.unit_one, inv_one, Units.val_one, one_pow, mul_one]
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t)
  let φ : MvPolynomial (Fin 2) B.RLoc →+* L := algebraMap _ _
  let c : L := IsLocalization.Away.invSelf (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t)
  have hcomp : (algebraMap (Away 𝒜₂ (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t)) L).comp
      (veroneseEval B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t) =
      eval₂Hom (φ.comp (algebraMap B.RLoc (MvPolynomial (Fin 2) B.RLoc)))
        (fun s ↦ c * φ (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) s)) := by
    refine ringHom_ext (fun r ↦ ?_) fun s ↦ ?_
    · rw [RingHom.comp_apply, veroneseEval, eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply,
        HomogeneousLocalization.algebraMap_apply]
      exact (HomogeneousLocalization.val_algebraMap _ _ r).trans
        (IsScalarTower.algebraMap_apply B.RLoc (MvPolynomial (Fin 2) B.RLoc) L r)
    · rw [RingHom.comp_apply, veroneseEval, eval₂Hom_X', HomogeneousLocalization.algebraMap_apply,
        Away.val_mk, eval₂Hom_X']
      dsimp only [c, φ, IsLocalization.Away.invSelf]
      rw [← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
      congr 1; ext; simp
  have heval : eval₂Hom (φ.comp (algebraMap B.RLoc (MvPolynomial (Fin 2) B.RLoc)))
      (fun s ↦ φ (vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) s)) =
      φ.comp ((veronese 𝒜₂ D).val.toRingHom.comp (veroneseTGradedHom B N).toRingHom) := by
    refine ringHom_ext (fun r ↦ ?_) fun s ↦ ?_
    · rw [MvPolynomial.algebraMap_eq, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]
      change φ (MvPolynomial.C r) = φ (((veroneseTGradedHom B N).toRingHom (MvPolynomial.C r) :
        veronese 𝒜₂ D) : MvPolynomial (Fin 2) B.RLoc)
      simp only [veroneseTGradedHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq]
    · simp only [eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      congr 1; change vgElem B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) s =
        ((MvPolynomial.aeval (vgGenVeronese B N) (MvPolynomial.X s) : veronese 𝒜₂ D) :
          MvPolynomial (Fin 2) B.RLoc)
      rw [MvPolynomial.aeval_X]; rfl
  have ha_hom : a.IsHomogeneous k :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mp (by simpa only [smul_eq_mul, mul_one] using ha)
  change ((algebraMap _ L).comp (veroneseEval B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) t)) a = _
  rw [hcomp]; change eval₂ _ _ a = _; rw [ha_hom.eval₂_const_mul]; change c ^ k * eval₂Hom _ _ a = _
  rw [heval, RingHom.comp_apply, RingHom.comp_apply, Away.val_mk]
  change c ^ k * φ (((veroneseTGradedHom B N a : veronese 𝒜₂ D) : MvPolynomial (Fin 2) B.RLoc)) = _
  dsimp only [c, φ, IsLocalization.Away.invSelf]
  rw [← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap, Localization.mk_pow,
    Localization.mk_mul, one_pow, one_mul, mul_one]; rfl

theorem nonempty_pullback_yMidProj_ℒ_mid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) :
    Nonempty ((InvertibleSheaf.pullback (yMidProj B hmN)).obj (ℒ_mid B hmN) ≅
      (InvertibleSheaf.pullback (yZeroProj B hmN)).obj (𝒪_proj1 B.RLoc (vgMid B N).D)) := by
  let _ := (vgMid B N).fintypeT; let D := (vgMid B N).D; have hD : 0 < D := (vgMid B N).hD
  have : NeZero D := ⟨hD.ne'⟩; let 𝒜₂ := MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc
  let 𝒜T := MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc; let 𝒜V := veroneseGrading 𝒜₂ D
  have hXcov : ⨆ t : (vgMid B N).T, Proj.basicOpen 𝒜T (MvPolynomial.X t) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le
  have hInvT : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜T).ringCatSheaf) (Proj.twistingSheaf 𝒜T 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun t : (vgMid B N).T ↦ MvPolynomial.X t)
      (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t)) hXcov 1
  have e_map : (Scheme.Modules.pullback (Proj.map (veroneseTGradedHom B N)
      (irrelevant_le_map_veroneseTGradedHom B N))).obj (Proj.twistingSheaf 𝒜T 1) ≅ Proj.twistingSheaf 𝒜V 1 :=
    Proj.pullbackTwistingSheafIso (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N)
      (fun t ↦ MvPolynomial.X t)
      (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t)) hXcov 1
  have e_ver : (Scheme.Modules.pullback (Proj.veroneseIso 𝒜₂ D).inv).obj (Proj.twistingSheaf 𝒜V 1) ≅
      Proj.twistingSheaf 𝒜₂ (D : ℤ) := by simpa [mul_one] using Proj.pullbackVeroneseTwistingSheafIso 𝒜₂ D 1
  have e_proj1 : (Scheme.Modules.pullback (projectiveLineIsoProjMvPolyGOne B.RLoc).hom).obj
      (Proj.twistingSheaf 𝒜₂ (D : ℤ)) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (D : ℤ) :=
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜₂ (D : ℤ)))
        (Proj.mapIso_hom _ _ _ _)) ≪≫
      Proj.pullbackTwistingSheafIso (mvPolyFinTwoGradedHomGOne B.RLoc) _ (fun i : Fin 2 ↦ MvPolynomial.X i)
        (fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i))
        (Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le) (D : ℤ)
  have hcomp : yMidProj B hmN ≫ yMidVeroneseProj B hmN =
      yZeroProj B hmN ≫ (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
        (Proj.veroneseIso 𝒜₂ D).inv ≫
          Proj.map (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N) := by
    rw [show yMidProj B hmN ≫ yMidVeroneseProj B hmN = yZeroToMvProj B hmN ≫
        projToVeronese B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) from projection_quotProjDesc _ _ _ _ _ _ _,
      yZeroToMvProj, projToVeronese_eq_veroneseIso_inv_comp_map B N, Category.assoc]
  have hL_eq : LineBundleClass.mk ((InvertibleSheaf.pullback (yMidProj B hmN)).obj (ℒ_mid B hmN)) =
      LineBundleClass.mk
        ((InvertibleSheaf.pullback (yZeroProj B hmN)).obj (𝒪_proj1 B.RLoc (vgMid B N).D)) := by
    simp only [ℒ_mid, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hcomp]
    rw [← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
      ← LineBundleClass.pullback_comp]
    let ℒT : InvertibleSheaf (Proj 𝒜T) := ⟨Proj.twistingSheaf 𝒜T 1, hInvT⟩
    let ℒV : InvertibleSheaf (Proj 𝒜V) := ⟨Proj.twistingSheaf 𝒜V 1,
      (SheafOfModules.isInvertible (Proj 𝒜V)).prop_of_iso e_map
        ((InvertibleSheaf.pullback (Proj.map (veroneseTGradedHom B N)
          (irrelevant_le_map_veroneseTGradedHom B N))).obj ℒT).property⟩
    let ℒ₂ : InvertibleSheaf (Proj 𝒜₂) := ⟨Proj.twistingSheaf 𝒜₂ (D : ℤ),
      (SheafOfModules.isInvertible (Proj 𝒜₂)).prop_of_iso e_ver
        ((InvertibleSheaf.pullback (Proj.veroneseIso 𝒜₂ D).inv).obj ℒV).property⟩
    rw [show LineBundleClass.pullback (Proj.map (veroneseTGradedHom B N)
          (irrelevant_le_map_veroneseTGradedHom B N)) (LineBundleClass.mk ℒT) =
        LineBundleClass.mk ℒV by rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]; exact ⟨e_map⟩,
      show LineBundleClass.pullback (Proj.veroneseIso 𝒜₂ D).inv (LineBundleClass.mk ℒV) =
        LineBundleClass.mk ℒ₂ by rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]; exact ⟨e_ver⟩,
      show LineBundleClass.pullback (projectiveLineIsoProjMvPolyGOne B.RLoc).hom
          (LineBundleClass.mk ℒ₂) = LineBundleClass.mk (𝒪_proj1 B.RLoc D) by
        rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]; exact ⟨e_proj1⟩,
      LineBundleClass.pullback_mk]
  obtain ⟨eObj⟩ := LineBundleClass.mk_eq_mk_iff.mp hL_eq
  exact ⟨ObjectProperty.isoMk (SheafOfModules.isInvertible _) eObj⟩

end LineBundlePullback

end Lib.HilbertModularForms.Silliman.DegreeOne
