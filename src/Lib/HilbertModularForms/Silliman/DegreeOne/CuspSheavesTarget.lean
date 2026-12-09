module

public import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspSplitBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInvar
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Clopen
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBridge
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Target Boundary Module, Sheaf `𝒬_loc`, Trivialization, and `eB_loc` (`g = 1`)

Constructs:
1. Boundary module `bdryMod B pe := Gamma1CuspsUnram pe m → B.RLoc` with twisted
   `(ZMod (pe * m))ˣ` action `ρbdryMod`, `M_bdry B pe := tilde bdryMod`, `𝒬_loc := (iBdry)_* M_bdry`.
2. `nonempty_trivial_pullback_iBdry`: triviality of `iBdry^* ℒ` on `Spec (.of (bdryRing B pe))`
   by gluing local trivializations on the clopen orbit components.
3. `B_loc`, `ρB_loc`, `eB_loc`, and `heB_loc` via `exists_equivariant_eB_of_trivBdry`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup IsLocalRing Limits
  MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
  TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BoundaryTarget

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def bdryRingToModHom (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    bdryRing B pe →+* (Gamma1CuspsUnram pe m → B.RLoc) :=
  RingHom.pi fun u ↦ Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) (cuspOrbitProj pe m u)

@[nolint unusedArguments]
def bdryMod (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] : Type :=
  Gamma1CuspsUnram pe m → B.RLoc

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    AddCommGroup (bdryMod B pe) :=
  inferInstanceAs (AddCommGroup (Gamma1CuspsUnram pe m → B.RLoc))

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    Module (bdryRing B pe) (bdryMod B pe) :=
  Module.compHom (Gamma1CuspsUnram pe m → B.RLoc) (bdryRingToModHom B pe)

lemma bdryMod_smul_apply (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (f : bdryRing B pe) (φ : bdryMod B pe) (u : Gamma1CuspsUnram pe m) :
    (f • φ) u = f (cuspOrbitProj pe m u) * φ u := rfl

lemma bdryMod_ext {B : RLocCyclotomicBridge p hm hcop E} {pe : ℕ} [NeZero pe]
    {φ ψ : bdryMod B pe} (h : ∀ u, φ u = ψ u) : φ = ψ :=
  funext h

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    Module.Finite (bdryRing B pe) (bdryMod B pe) := by
  let e_u (u : Gamma1CuspsUnram pe m) : bdryMod B pe := Pi.single u (1 : B.RLoc)
  refine Module.Finite.of_surjective
    ({ toFun := fun (c : Gamma1CuspsUnram pe m → bdryRing B pe) ↦ ∑ u, c u • e_u u
       map_add' := fun c₁ c₂ ↦ by
         rw [← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun u _ ↦ add_smul (c₁ u) (c₂ u) (e_u u)
       map_smul' := fun r c ↦ by
         rw [Finset.smul_sum]
         refine Finset.sum_congr rfl fun u _ ↦ ?_
         change (r * c u) • e_u u = r • (c u • e_u u)
         exact mul_smul r (c u) (e_u u) } :
      (Gamma1CuspsUnram pe m → bdryRing B pe) →ₗ[bdryRing B pe] bdryMod B pe) ?_
  intro φ
  refine ⟨fun u _ ↦ φ u, bdryMod_ext fun v ↦ ?_⟩
  change (∑ u : Gamma1CuspsUnram pe m, ((fun _ : CuspOrbits pe m ↦ φ u) : bdryRing B pe) • e_u u) v = φ v
  have hsum : (∑ u : Gamma1CuspsUnram pe m, ((fun _ : CuspOrbits pe m ↦ φ u) : bdryRing B pe) • e_u u) v =
      ∑ u : Gamma1CuspsUnram pe m, φ u * Pi.single (M := fun _ ↦ B.RLoc) u (1 : B.RLoc) v :=
    Finset.sum_apply _ _ _
  rw [hsum, Finset.sum_eq_single v]
  · simp only [Pi.single_eq_same, mul_one]
  · intro u _ huv; simp only [Pi.single_eq_of_ne huv.symm, mul_zero]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

def ρbdryModFun (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (a : (ZMod (pe * m))ˣ) : Module.End (bdryRing B pe) (bdryMod B pe) where
  toFun := fun φ u ↦ (cuspKappa a u : ℤ) • φ (a⁻¹ • u)
  map_add' φ ψ := bdryMod_ext fun u ↦ by
    change (cuspKappa a u : ℤ) • (φ (a⁻¹ • u) + ψ (a⁻¹ • u)) =
      (cuspKappa a u : ℤ) • φ (a⁻¹ • u) + (cuspKappa a u : ℤ) • ψ (a⁻¹ • u)
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_add]
  map_smul' f φ := bdryMod_ext fun u ↦ by
    change (cuspKappa a u : ℤ) • (f (cuspOrbitProj pe m (a⁻¹ • u)) * φ (a⁻¹ • u)) =
      f (cuspOrbitProj pe m u) * ((cuspKappa a u : ℤ) • φ (a⁻¹ • u))
    rw [cuspOrbitProj_smul, zsmul_eq_mul, zsmul_eq_mul]; ring

def ρbdryMod (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    (ZMod (pe * m))ˣ →* Module.End (bdryRing B pe) (bdryMod B pe) where
  toFun := ρbdryModFun B pe
  map_one' := LinearMap.ext fun φ ↦ bdryMod_ext fun u ↦ by
    change (cuspKappa 1 u : ℤ) • φ ((1 : (ZMod (pe * m))ˣ)⁻¹ • u) = φ u
    rw [inv_one, one_smul, cuspKappa_one u, Units.val_one, one_zsmul]
  map_mul' a b := LinearMap.ext fun φ ↦ bdryMod_ext fun u ↦ by
    change (cuspKappa (a * b) u : ℤ) • φ ((a * b)⁻¹ • u) =
      (cuspKappa a u : ℤ) • ((cuspKappa b (a⁻¹ • u) : ℤ) • φ (b⁻¹ • (a⁻¹ • u)))
    rw [cuspKappa_mul hpe, mul_inv_rev, mul_smul, Units.val_mul,
      zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring

def M_bdry (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    (Spec (.of (bdryRing B pe))).Modules :=
  tilde (R := CommRingCat.of (bdryRing B pe)) (ModuleCat.of (bdryRing B pe) (bdryMod B pe))

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    (M_bdry B pe).IsQuasicoherent :=
  inferInstanceAs (tilde (R := CommRingCat.of (bdryRing B pe))
    (ModuleCat.of (bdryRing B pe) (bdryMod B pe))).IsQuasicoherent

instance (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    (M_bdry B pe).IsFiniteType :=
  ModuleCat.isFiniteType_tilde (R := CommRingCat.of (bdryRing B pe))
    (ModuleCat.of (bdryRing B pe) (bdryMod B pe))

def ρM_bdry (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    (ZMod (pe * m))ˣ →* CategoryTheory.End (M_bdry B pe) :=
  tildeAction (ρbdryMod B pe hpe)

def 𝒬_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    (yMid B (dvd_mul_left m pe)).Modules :=
  (Scheme.Modules.pushforward (iBdry C hcop_pe)).obj (M_bdry B pe)

theorem isQuasicoherent_𝒬_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) : (𝒬_loc C hcop_pe).IsQuasicoherent :=
  let _ := isClosedImmersion_iBdry C hN3 hcop_pe
  (isQuasicoherent_and_isFiniteType_closedPushforward (iBdry C hcop_pe) (M_bdry B pe)).1

theorem isFiniteType_𝒬_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) : (𝒬_loc C hcop_pe).IsFiniteType :=
  let _ := isClosedImmersion_iBdry C hN3 hcop_pe
  (isQuasicoherent_and_isFiniteType_closedPushforward (iBdry C hcop_pe) (M_bdry B pe)).2

def ρ𝒬_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    (ZMod (pe * m))ˣ →* CategoryTheory.End (𝒬_loc C hcop_pe) :=
  pushforwardAction (iBdry C hcop_pe) (ρM_bdry B pe hpe)

theorem nonempty_trivial_pullback_iBdry {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (ℒ : InvertibleSheaf (yMid B (dvd_mul_left m pe))) :
    Nonempty ((InvertibleSheaf.pullback (iBdry C hcop_pe)).obj ℒ ≅
      InvertibleSheaf.trivial (Spec (.of (bdryRing B pe)))) := by
  let Z := Spec (.of (bdryRing B pe))
  let L := (InvertibleSheaf.pullback (iBdry C hcop_pe)).obj ℒ
  let f : ∀ c : CuspOrbits pe m, Spec (.of B.RLoc) ⟶ Z := fun c ↦
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c))
  let U : CuspOrbits pe m → Z.Opens := fun c ↦ (f c) ''ᵁ ⊤
  have hcov : ⨆ c : CuspOrbits pe m, U c = ⊤ := top_unique fun z _ ↦ by
    let eZ := asIso (AlgebraicGeometry.sigmaSpec (fun _ : CuspOrbits pe m ↦ CommRingCat.of B.RLoc))
    obtain ⟨c, z₀, hz₀⟩ := (sigmaOpenCover (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc))).exists_eq
      (eZ.inv.base z)
    refine Opens.mem_iSup.mpr ⟨c, z₀, trivial, ?_⟩
    have h1 : (Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c ≫ eZ.hom) z₀ = z := by
      change eZ.hom ((sigmaOpenCover (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc))).f c z₀) = z
      rw [hz₀, ← Scheme.Hom.comp_apply, eZ.inv_hom_id]; rfl
    have h2 : Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c ≫ eZ.hom = f c :=
      AlgebraicGeometry.ι_sigmaSpec (fun _ : CuspOrbits pe m ↦ CommRingCat.of B.RLoc) c
    rw [h2] at h1
    exact h1
  have hdisj (c₁ c₂ : CuspOrbits pe m) (hne : c₁ ≠ c₂) : Disjoint (U c₁) (U c₂) := by
    rw [disjoint_iff]
    apply eq_bot_iff.mpr
    rintro z ⟨⟨z₁, _, rfl⟩, ⟨z₂, _, hz₂⟩⟩
    exfalso
    have hzero : (Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc)) c₁ = 0 :=
      Pi.single_eq_of_ne hne _
    have hmem' : Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc) ∈
        (f c₁ z₁ : PrimeSpectrum (bdryRing B pe)).asIdeal := by
      change Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c₁
        (Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc)) ∈ z₁.asIdeal
      change (Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc)) c₁ ∈ z₁.asIdeal
      rw [hzero]; exact z₁.asIdeal.zero_mem
    have hz₂' : (f c₂ z₂ : PrimeSpectrum (bdryRing B pe)).asIdeal =
        (f c₁ z₁ : PrimeSpectrum (bdryRing B pe)).asIdeal :=
      congrArg (fun x : Z ↦ (x : PrimeSpectrum (bdryRing B pe)).asIdeal) hz₂
    rw [← hz₂'] at hmem'
    have htop : (1 : B.RLoc) ∈ z₂.asIdeal := by
      change Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c₂
        (Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc)) ∈ z₂.asIdeal at hmem'
      change Pi.single (M := fun _ ↦ B.RLoc) c₂ (1 : B.RLoc) c₂ ∈ z₂.asIdeal at hmem'
      rwa [Pi.single_eq_same] at hmem'
    exact z₂.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr htop)
  let e_img (c : CuspOrbits pe m) :
      SheafOfModules.unit (U c).toScheme.ringCatSheaf ≅ L.obj.restrict (U c).ι :=
    let hmk : LineBundleClass.mk ((InvertibleSheaf.pullback (f c)).obj L) =
        LineBundleClass.mk (InvertibleSheaf.trivial (Spec (.of B.RLoc))) :=
      Subsingleton.elim _ _
    let htriv : Nonempty (((InvertibleSheaf.pullback (f c)).obj L).obj ≅
        (InvertibleSheaf.trivial (Spec (.of B.RLoc))).obj) :=
      LineBundleClass.mk_eq_mk_iff.mp hmk
    let e_base : SheafOfModules.unit (Spec (.of B.RLoc)).ringCatSheaf ≅
        (L.obj.restrict (f c) : (Spec (.of B.RLoc)).Modules) :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫
        eqToIso (InvertibleSheaf.trivial_obj _).symm ≪≫
        htriv.some.symm ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj (f c) L) ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback (f c)).app L.obj).symm
    let e₁ : SheafOfModules.unit (⊤ : (Spec (.of B.RLoc)).Opens).toScheme.ringCatSheaf ≅
        (L.obj.restrict (f c)).restrict (⊤ : (Spec (.of B.RLoc)).Opens).ι :=
      (Scheme.Modules.restrictUnitIso (⊤ : (Spec (.of B.RLoc)).Opens).ι).symm ≪≫
        (Scheme.Modules.restrictFunctor (⊤ : (Spec (.of B.RLoc)).Opens).ι).mapIso e_base
    Scheme.Modules.unitIsoRestrictImage (f c) ⊤ e₁
  let e_j (c : CuspOrbits pe m) :
      (Scheme.Modules.restrictFunctor (U c).ι).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
        (Scheme.Modules.restrictFunctor (U c).ι).obj L.obj :=
    Scheme.Modules.restrictUnitIso (U c).ι ≪≫ e_img c
  let hdisj' : Pairwise (Function.onFun Disjoint U) := fun _ _ hne ↦ hdisj _ _ hne
  let eGlue : Scheme.Modules.disjointGlue U
        (fun c ↦ (Scheme.Modules.restrictFunctor (U c).ι).obj (SheafOfModules.unit Z.ringCatSheaf)) ≅
      Scheme.Modules.disjointGlue U (fun c ↦ (Scheme.Modules.restrictFunctor (U c).ι).obj L.obj) :=
    { hom := Scheme.Modules.disjointGlue.lift U _ fun c ↦
        Scheme.Modules.disjointGlue.π U _ c ≫ (Scheme.Modules.pushforward (U c).ι).map (e_j c).hom
      inv := Scheme.Modules.disjointGlue.lift U _ fun c ↦
        Scheme.Modules.disjointGlue.π U _ c ≫ (Scheme.Modules.pushforward (U c).ι).map (e_j c).inv
      hom_inv_id := by
        apply Scheme.Modules.disjointGlue.hom_ext
        intro c
        rw [Category.assoc, Scheme.Modules.disjointGlue.lift_π, Category.id_comp,
          ← Category.assoc, Scheme.Modules.disjointGlue.lift_π, Category.assoc,
          ← CategoryTheory.Functor.map_comp, (e_j c).hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      inv_hom_id := by
        apply Scheme.Modules.disjointGlue.hom_ext
        intro c
        rw [Category.assoc, Scheme.Modules.disjointGlue.lift_π, Category.id_comp,
          ← Category.assoc, Scheme.Modules.disjointGlue.lift_π, Category.assoc,
          ← CategoryTheory.Functor.map_comp, (e_j c).inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id] }
  let eObj : SheafOfModules.unit Z.ringCatSheaf ≅ L.obj :=
    Scheme.Modules.clopenCoverProductIso U hcov hdisj' (SheafOfModules.unit Z.ringCatSheaf) ≪≫
      eGlue ≪≫ (Scheme.Modules.clopenCoverProductIso U hcov hdisj' L.obj).symm
  let eTrivObj : (SheafOfModules.isInvertible Z).ι.obj L ≅
      (SheafOfModules.isInvertible Z).ι.obj (InvertibleSheaf.trivial Z) :=
    eObj.symm ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit Z.ringCatSheaf).symm ≪≫
      eqToIso (InvertibleSheaf.trivial_obj Z).symm
  exact ⟨(SheafOfModules.isInvertible Z).ι.preimageIso eTrivObj⟩

/-- Restriction map `Γ(yMid, ⊤) →+* bdryRing B pe` induced by `iBdry`. -/
def bdryBaseHom {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    Γ(yMid B (dvd_mul_left m pe), ⊤) →+* bdryRing B pe :=
  (Scheme.ΓSpecIso (.of (bdryRing B pe))).hom.hom.comp (iBdry C hcop_pe).appTop.hom

/-- Target boundary module type `B_loc C hcop_pe k := bdryMod B pe`, carrying its
`Γ(yMid, ⊤)`-module structure via `bdryBaseHom`. -/
@[nolint unusedArguments]
def B_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (_C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (_hcop_pe : Nat.Coprime m pe)
    (_k : ℕ) : Type :=
  bdryMod B pe

instance {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ) :
    AddCommGroup (B_loc C hcop_pe k) :=
  inferInstanceAs (AddCommGroup (bdryMod B pe))

instance {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ) :
    Module Γ(yMid B (dvd_mul_left m pe), ⊤) (B_loc C hcop_pe k) :=
  Module.compHom (bdryMod B pe) (bdryBaseHom C hcop_pe)

def ρB_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) :
    (ZMod (pe * m))ˣ →* Module.End Γ(yMid B (dvd_mul_left m pe), ⊤) (B_loc C hcop_pe k) where
  toFun a :=
    { toFun := fun φ ↦ ρbdryMod B pe hpe a φ
      map_add' := map_add (ρbdryMod B pe hpe a)
      map_smul' := fun r φ ↦ by
        let φ' : bdryMod B pe := φ
        exact (ρbdryMod B pe hpe a).map_smul (bdryBaseHom C hcop_pe r) φ' }
  map_one' := LinearMap.ext fun φ ↦ by
    let φ' : bdryMod B pe := φ
    change ρbdryMod B pe hpe 1 φ' = φ'
    rw [map_one]; rfl
  map_mul' a b := LinearMap.ext fun φ ↦ by
    rw [mul_apply_eq_comp]
    let φ' : bdryMod B pe := φ
    change ρbdryMod B pe hpe (a * b) φ' = ρbdryMod B pe hpe a (ρbdryMod B pe hpe b φ')
    rw [map_mul]; rfl

theorem exists_eB_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (k q : ℕ) :
    let _ := isClosedImmersion_iBdry C hN3 hcop_pe
    ∃ e : B_loc C hcop_pe k ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)]
      Γ((TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ 𝒬_loc C hcop_pe, ⊤),
      IsEquivariant (ρB_loc C hcop_pe hpe k)
        (sectionsAction ⊤ (tensorLeftAction _ (ρ𝒬_loc C hcop_pe hpe))) e.toLinearMap := by
  let _ := isClosedImmersion_iBdry C hN3 hcop_pe
  let M₀ := ModuleCat.of (bdryRing B pe) (bdryMod B pe)
  have _ : IsIso (tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤) :=
    tilde.isIso_toOpen_top (R := CommRingCat.of (bdryRing B pe)) (M := M₀)
  let e₀ : B_loc C hcop_pe k ≃+ Γ(M_bdry B pe, ⊤) :=
    AddEquiv.ofBijective (AlgebraicGeometry.tildeToTop (R := CommRingCat.of (bdryRing B pe)) M₀).toAddMonoidHom
      (ConcreteCategory.bijective_of_isIso (tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤))
  refine exists_equivariant_eB_of_trivBdry (iBdry C hcop_pe) (ℒ_mid B (dvd_mul_left m pe))
    (nonempty_trivial_pullback_iBdry C hcop_pe (ℒ_mid B (dvd_mul_left m pe)))
    (M_bdry B pe) (ρM_bdry B pe hpe) (ρB_loc C hcop_pe hpe k) e₀ ?_ ?_ q
  · intro a b
    let b' : bdryMod B pe := b
    let r₀ : CommRingCat.of (bdryRing B pe) := bdryBaseHom C hcop_pe a
    let e_top := tilde.isoTop (R := CommRingCat.of (bdryRing B pe)) M₀
    have he0_eq (x : bdryMod B pe) :
        (tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤).hom x = e_top.hom.hom x :=
      (ConcreteCategory.congr_hom
        (tilde.isoTop_hom (R := CommRingCat.of (bdryRing B pe)) M₀) x).symm
    have hid : ((Spec (.of (bdryRing B pe))).presheaf.map
        (⊤ : (Spec (.of (bdryRing B pe))).Opens).leTop.op)
        ((Scheme.ΓSpecIso (.of (bdryRing B pe))).inv r₀) = (iBdry C hcop_pe).appTop a := by
      rw [show (⊤ : (Spec (.of (bdryRing B pe))).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _,
        (Spec (.of (bdryRing B pe))).presheaf.map_id, CategoryTheory.id_apply]
      change (Scheme.ΓSpecIso (.of (bdryRing B pe))).inv
        ((Scheme.ΓSpecIso (.of (bdryRing B pe))).hom ((iBdry C hcop_pe).appTop a)) = _
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    have hsm := (Scheme.Modules.smul_Spec_def (M := M_bdry B pe) (U := ⊤) r₀ (e₀ b)).symm
    rw [hid] at hsm
    have hinj : Function.Injective e_top.inv.hom := fun u v huv ↦
      (ConcreteCategory.congr_hom e_top.inv_hom_id u).symm.trans
        ((congrArg e_top.hom.hom huv).trans (ConcreteCategory.congr_hom e_top.inv_hom_id v))
    refine hinj ?_
    have hL : e_top.inv.hom (e₀ (a • b)) = r₀ • b' := by
      change e_top.inv.hom ((tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤).hom
        (r₀ • b')) = r₀ • b'
      rw [he0_eq (r₀ • b')]
      exact ConcreteCategory.congr_hom e_top.hom_inv_id (r₀ • b')
    have hm := e_top.inv.hom.map_smul r₀ (e₀ b)
    have hR : e_top.inv.hom ((iBdry C hcop_pe).appTop a • e₀ b) = r₀ • b' := by
      refine (congrArg e_top.inv.hom hsm).trans (hm.trans ?_)
      congr 1
      change e_top.inv.hom ((tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤).hom b') = b'
      rw [he0_eq b']
      exact ConcreteCategory.congr_hom e_top.hom_inv_id b'
    exact hL.trans hR.symm
  · intro g b
    let b' : bdryMod B pe := b
    change (tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤).hom
        (ρbdryMod B pe hpe g b') =
      ((tilde.map (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.ofHom (ρbdryMod B pe hpe g))).val.app (op ⊤))
        ((tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤).hom b')
    exact (tilde_map_val_app_toOpen (R := CommRingCat.of (bdryRing B pe))
      (ModuleCat.ofHom (ρbdryMod B pe hpe g)) ⊤ b').symm

def eB_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (k q : ℕ) :
    B_loc C hcop_pe k ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)]
      Γ((TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ 𝒬_loc C hcop_pe, ⊤) :=
  (exists_eB_loc C hN3 hcop_pe hpe k q).choose

theorem heB_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (k q : ℕ) :
    IsEquivariant (ρB_loc C hcop_pe hpe k)
      (sectionsAction ⊤ (tensorLeftAction _ (ρ𝒬_loc C hcop_pe hpe)))
      (eB_loc C hN3 hcop_pe hpe k q).toLinearMap :=
  (exists_eB_loc C hN3 hcop_pe hpe k q).choose_spec

end BoundaryTarget

end Lib.HilbertModularForms.Silliman.DegreeOne
