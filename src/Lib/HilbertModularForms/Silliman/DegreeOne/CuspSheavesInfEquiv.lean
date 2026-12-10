module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInvar
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Invariant Infinity Chart `T_inf`, `i_inf`, and Local `cuspConstTermHom` Equivariance (`g = 1`)

Constructs:
1. `yZeroInfOpen`, `T_inf`, `A_inf_inv`, `j_inf : Spec (.of (A_inf_inv B pe)) ⟶ yMid`, `eInfRing`.
2. `evCuspInf`, `evOrb`, `evBdry`, `i_inf`, `i_inf_comp_j_inf : i_inf ≫ j_inf = iBdry`.
3. `cuspConstTermHom_equivariant_inf`: `(ZMod (pe * m))ˣ`-equivariance of `cuspConstTermHom`
   for ALL local infinity-chart sections `x : root12Submodule A_inf K W.aInf`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MulOpposite Opposite Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfChartAndBdryFactor

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def yZeroInfOpen (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    (yZero B hmN).Opens :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)).opensRange

lemma isAffineOpen_yZeroInfOpen (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsAffineOpen (yZeroInfOpen B hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  isAffineOpen_opensRange (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN))

lemma isInvariant_yZeroInfOpen (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : (yZeroInfOpen B hmN).IsInvariant (yZeroAut B hmN) := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  rw [Scheme.Opens.isInvariant_iff]
  intro g
  ext x
  have hsq (k : (ZMod N)ˣ) :
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫
        (yZeroAut B hmN k).asIso.hom =
      Spec.map (CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN rfl
        {((jUnit (N := N) hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) k).toRingHom) ≫
        projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) := by
    change projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫
        yZeroActHom_aux B hmN rfl k = _
    exact (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc _ _ _
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := hx
    have hm_inv : ((yZeroAut B hmN g).asIso.hom ≫ (yZeroAut B hmN g⁻¹).asIso.hom) = 𝟙 _ := by
      have h1 : (yZeroAut B hmN (g⁻¹ * g)).asIso.hom =
          (yZeroAut B hmN g).asIso.hom ≫ (yZeroAut B hmN g⁻¹).asIso.hom := by
        rw [map_mul, Aut.mul_asIso]; rfl
      rw [← h1, inv_mul_cancel, map_one, Aut.one_asIso]; rfl
    have hinv_x : (yZeroAut B hmN g⁻¹).asIso.hom ((yZeroAut B hmN g).asIso.hom x) = x := by
      rw [← Scheme.Hom.comp_apply, hm_inv]; rfl
    have hpt := congrArg (fun f : Spec _ ⟶ yZero B hmN ↦ f u) (hsq g⁻¹)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hu, hinv_x] at hpt
    exact ⟨_, hpt.symm⟩
  · intro ⟨u, hu⟩
    have hpt := congrArg (fun f : Spec _ ⟶ yZero B hmN ↦ f u) (hsq g)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hu] at hpt
    exact ⟨_, hpt.symm⟩

def T_inf (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    InvariantAffineOpens (yZeroAut B hmN) :=
  ⟨yZeroInfOpen B hmN, isAffineOpen_yZeroInfOpen B hmN, isInvariant_yZeroInfOpen B hmN⟩

abbrev A_inf_inv (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] : Type :=
  let hmN := dvd_mul_left m pe
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  FixedPoints.subring Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    CommRing (A_inf_inv B pe) := by
  dsimp only [A_inf_inv]; infer_instance

def j_inf (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    Spec (.of (A_inf_inv B pe)) ⟶ yMid B (dvd_mul_left m pe) :=
  chartι (yZeroAut B (dvd_mul_left m pe)) (T_inf B (dvd_mul_left m pe))

instance isOpenImmersion_j_inf (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    IsOpenImmersion (j_inf B pe) :=
  TauCeti.InvariantQuotient.instIsOpenImmersionChartι (T_inf B (dvd_mul_left m pe))

def eInfSpecIso (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    Spec (.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) ≅
      Spec Γ(yZero B hmN, (T_inf B hmN).val) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  IsOpenImmersion.isoOfRangeEq (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN))
    (T_inf B hmN).property.1.fromSpec (by rw [(T_inf B hmN).property.1.range_fromSpec]; rfl)

lemma eInfSpecIso_hom_fromSpec (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    (eInfSpecIso B hmN).hom ≫ (T_inf B hmN).property.1.fromSpec =
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _
    (by rw [(T_inf B hmN).property.1.range_fromSpec]; rfl)

def eInfRing (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    Γ(yZero B hmN, (T_inf B hmN).val) ≃+*
      projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let eApp : Γ(Spec Γ(yZero B hmN, (T_inf B hmN).val), ⊤) ≅
      Γ(Spec (.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))), ⊤) :=
    { hom := (eInfSpecIso B hmN).hom.appTop
      inv := (eInfSpecIso B hmN).inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] }
  let eTop := (Scheme.ΓSpecIso Γ(yZero B hmN, (T_inf B hmN).val)).symm ≪≫ eApp ≪≫
    Scheme.ΓSpecIso (.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)))
  eTop.commRingCatIsoToRingEquiv

lemma specMap_eInfRing (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    Spec.map (CommRingCat.ofHom (eInfRing B hmN).toRingHom) = (eInfSpecIso B hmN).hom := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let S := Γ(yZero B hmN, (T_inf B hmN).val)
  let R := CommRingCat.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
  have h1 : Spec.map (CommRingCat.ofHom (eInfRing B hmN).toRingHom) =
      Spec.map (Scheme.ΓSpecIso R).hom ≫ Spec.map (eInfSpecIso B hmN).hom.appTop ≫
        Spec.map (Scheme.ΓSpecIso S).inv := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  have hR : Spec.map (Scheme.ΓSpecIso R).hom = (Spec R).toSpecΓ := by
    rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso R).inv),
      toSpecΓ_SpecMap_ΓSpecIso_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  rw [h1, hR, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

def evCuspInf {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (u : Gamma1CuspsUnram pe m) : A_inf_inv B pe →+* B.RLoc :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  (cuspEvalHom C hcop_pe u.rep u.hrep).toRingHom.comp
    ((eInfRing B hmN).toRingHom.comp (FixedPoints.subring _ _).subtype)

private lemma specMap_evCuspInf {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (u : Gamma1CuspsUnram pe m) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
    Spec.map (CommRingCat.ofHom (evCuspInf C hcop_pe u)) =
      Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe u.rep u.hrep).toRingHom) ≫
        (eInfSpecIso B hmN).hom ≫
        AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  dsimp only [evCuspInf]
  rw [← specMap_eInfRing B hmN, AffineInvariantQuotient.projection_def,
    ← Spec.map_comp, ← Spec.map_comp]; rfl

private lemma ringHom_eq_of_specMap_eq {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g := by
  have htop := congrArg (fun φ : Spec (.of S) ⟶ Spec (.of R) ↦
    (Scheme.ΓSpecIso (.of R)).inv ≫ φ.appTop ≫ (Scheme.ΓSpecIso (.of S)).hom) h
  have hs (k : R →+* S) : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom k)).appTop ≫
      (Scheme.ΓSpecIso (.of S)).hom = CommRingCat.ofHom k := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [hs f, hs g] at htop
  exact congrArg CommRingCat.Hom.hom htop

lemma evCuspInf_eq_of_orbit_eq {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {u₁ u₂ : Gamma1CuspsUnram pe m}
    (horb : cuspOrbitProj pe m u₁ = cuspOrbitProj pe m u₂) :
    evCuspInf C hcop_pe u₁ = evCuspInf C hcop_pe u₂ := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  have hrel : (cuspOrbitSetoid pe m).r ⟨u₁.rep, u₁.hrep⟩ ⟨u₂.rep, u₂.hrep⟩ := by
    have hu₁ : Quotient.mk (cuspOrbitSetoid pe m) ⟨u₁.rep, u₁.hrep⟩ = cuspOrbitProj pe m u₁ :=
      congrArg (cuspOrbitProj pe m) (Gamma1CuspsUnram.mk_rep u₁)
    have hu₂ : Quotient.mk (cuspOrbitSetoid pe m) ⟨u₂.rep, u₂.hrep⟩ = cuspOrbitProj pe m u₂ :=
      congrArg (cuspOrbitProj pe m) (Gamma1CuspsUnram.mk_rep u₂)
    exact Quotient.exact (hu₁.trans (horb.trans hu₂.symm))
  obtain ⟨g, γ, hγ, horbSL⟩ := hrel
  refine ringHom_eq_of_specMap_eq ?_
  rw [specMap_evCuspInf, specMap_evCuspInf]
  let f₁ := Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe u₁.rep u₁.hrep).toRingHom) ≫
    (eInfSpecIso B hmN).hom
  let f₂ := Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe u₂.rep u₂.hrep).toRingHom) ≫
    (eInfSpecIso B hmN).hom
  have hev : cuspEvalHom C hcop_pe (γ * u₁.rep) (dvd_left_mul_diagSL u₁.hrep hγ) =
      cuspEvalHom C hcop_pe u₂.rep u₂.hrep :=
    cuspEvalHom_eq_of_cuspOrbitOfSL2Z_eq C hcop_pe hpe (dvd_left_mul_diagSL u₁.hrep hγ)
      u₂.hrep horbSL
  have hf1_from : f₁ ≫ (T_inf B hmN).property.1.fromSpec = cuspMor C hcop_pe u₁.rep u₁.hrep := by
    dsimp only [f₁]; rw [Category.assoc, eInfSpecIso_hom_fromSpec B hmN]; rfl
  have hf2_from : f₂ ≫ (T_inf B hmN).property.1.fromSpec = cuspMor C hcop_pe u₂.rep u₂.hrep := by
    dsimp only [f₂]; rw [Category.assoc, eInfSpecIso_hom_fromSpec B hmN]; rfl
  have hf1_eq : f₁ ≫ (T_inf B hmN).property.1.fromSpec ≫ (yZeroAut B hmN g).asIso.hom =
      f₂ ≫ (T_inf B hmN).property.1.fromSpec := by
    rw [← Category.assoc f₁, hf1_from, hf2_from, cuspMor_comp_yZeroAut C hcop_pe u₁.rep γ u₁.hrep hγ]
    simp only [cuspMor, hev]
  have hspecAction : f₁ ≫ (AffineInvariantQuotient.specAction Γ(yZero B hmN, (T_inf B hmN).val)
      (ZMod (pe * m))ˣ g).asIso.hom = f₂ := by
    rw [← cancel_mono (T_inf B hmN).property.1.fromSpec, Category.assoc,
      specAction_fromSpec (T_inf B hmN).property.1 (T_inf B hmN).property.2 g]
    exact hf1_eq
  calc f₁ ≫ AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ
      = f₁ ≫ (AffineInvariantQuotient.specAction Γ(yZero B hmN, (T_inf B hmN).val)
          (ZMod (pe * m))ˣ g).asIso.hom ≫
          AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ := by
        rw [AffineInvariantQuotient.specAction_asIso_hom, AffineInvariantQuotient.specComap_projection]
    _ = f₂ ≫ AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ := by
        rw [← Category.assoc, hspecAction]

def evOrb {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (c : CuspOrbits pe m) : A_inf_inv B pe →+* B.RLoc :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  (cuspEvalHom C hcop_pe c.rep c.hrep).toRingHom.comp
    ((eInfRing B hmN).toRingHom.comp (FixedPoints.subring _ _).subtype)

def evBdry {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    A_inf_inv B pe →+* bdryRing B pe :=
  RingHom.pi (evOrb C hcop_pe)

lemma evBdry_cuspOrbitProj {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (u : Gamma1CuspsUnram pe m) (a₀ : A_inf_inv B pe) :
    evBdry C hcop_pe a₀ (cuspOrbitProj pe m u) = evCuspInf C hcop_pe u a₀ := by
  let c := cuspOrbitProj pe m u
  let u₀ : Gamma1CuspsUnram pe m := Quotient.mk (gamma1CuspSetoid pe m) ⟨c.rep, c.hrep⟩
  have hco : cuspOrbitProj pe m u₀ = cuspOrbitProj pe m u :=
    Quotient.out_eq (s := cuspOrbitSetoid pe m) c
  have hc_eq := evCuspInf_eq_of_orbit_eq C hcop_pe hpe hco
  have hev₀ : cuspEvalHom C hcop_pe u₀.rep u₀.hrep = cuspEvalHom C hcop_pe c.rep c.hrep :=
    cuspEvalHom_eq_of_cuspOrbitOfSL2Z_eq C hcop_pe hpe u₀.hrep c.hrep
      (Quotient.exact (Gamma1CuspsUnram.mk_rep u₀))
  have hev_u₀ : evCuspInf C hcop_pe u₀ = evOrb C hcop_pe c := by
    ext a₀'; change cuspEvalHom C hcop_pe u₀.rep u₀.hrep _ = cuspEvalHom C hcop_pe c.rep c.hrep _
    rw [hev₀]
  exact congrArg (fun f : A_inf_inv B pe →+* B.RLoc ↦ f a₀) (hev_u₀.symm.trans hc_eq)

def i_inf {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    Spec (.of (bdryRing B pe)) ⟶ Spec (.of (A_inf_inv B pe)) :=
  Spec.map (CommRingCat.ofHom (evBdry C hcop_pe))

lemma i_inf_comp_j_inf {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    i_inf C hcop_pe ≫ j_inf B pe = iBdry C hcop_pe := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  let F : CuspOrbits pe m → CommRingCat := fun _ ↦ CommRingCat.of B.RLoc
  let eZ := asIso (AlgebraicGeometry.sigmaSpec F)
  change i_inf C hcop_pe ≫ j_inf B pe = eZ.inv ≫ iBdryMid C hcop_pe
  rw [Iso.eq_inv_comp]
  refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
  have h1 := AlgebraicGeometry.ι_sigmaSpec F c
  change (Limits.Sigma.ι _ c ≫ AlgebraicGeometry.sigmaSpec F) ≫ i_inf C hcop_pe ≫ j_inf B pe = _
  rw [h1]
  have hcomp : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c)) ≫
      i_inf C hcop_pe =
      Spec.map (CommRingCat.ofHom (evOrb C hcop_pe c)) := by
    rw [i_inf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  rw [← Category.assoc, hcomp, j_inf]
  let ev_c : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) →+* B.RLoc :=
    (cuspEvalHom C hcop_pe c.rep c.hrep).toRingHom
  let f_c : Spec (.of B.RLoc) ⟶ Spec Γ(yZero B hmN, (T_inf B hmN).val) :=
    Spec.map (CommRingCat.ofHom ev_c) ≫ (eInfSpecIso B hmN).hom
  have hsp : Spec.map (CommRingCat.ofHom (evOrb C hcop_pe c)) =
      f_c ≫ AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ := by
    dsimp only [evOrb, f_c, ev_c]
    rw [← specMap_eInfRing B hmN, AffineInvariantQuotient.projection_def, ← Spec.map_comp,
      ← Spec.map_comp]; rfl
  rw [hsp]
  change (f_c ≫ AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val)
    (ZMod (pe * m))ˣ) ≫ chartι (yZeroAut B hmN) (T_inf B hmN) = _
  rw [Category.assoc f_c, ← fromSpec_projection (hasInvariantAffineCover_yZero B hmN) (T_inf B hmN),
    ← Category.assoc]
  have hfc : f_c ≫ (T_inf B hmN).property.1.fromSpec = cuspMor C hcop_pe c.rep c.hrep := by
    dsimp only [f_c, ev_c]; rw [Category.assoc, eInfSpecIso_hom_fromSpec]; rfl
  rw [hfc]
  exact (Limits.Sigma.ι_comp_desc (cuspSectionMid C hcop_pe) c).symm

end InfChartAndBdryFactor

end Lib.HilbertModularForms.Silliman.DegreeOne
