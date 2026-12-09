module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBoundarySheaf
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGlobalSec
public import Lib.HilbertModularForms.Silliman.DegreeOne.StalkSectionHelpers
import Lib.HilbertModularForms.Geometry.Engine.CuspBoundarySkyscraper
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceBase

/-!
# Completed-Stalk Equivariant Splitting from Open-Neighborhood Sections (`g = 1`, `#10`)

Uses `exists_stalkMap_section` and `adicMapOfAddHom` from `StalkSectionHelpersGOne` to produce a
`Γ(Y, ⊤)`-linear `G`-equivariant completed-stalk splitting `HasCompletedStalkSplit` at every
boundary point `y ∈ Set.range iBdry.base` from equivariant basis lifts `b : ι → Γ(ℰ, V)` on an
open neighborhood `V` of `Set.range iBdry.base`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

private lemma tilde_toStalk_smul_aux {R : CommRingCat} (MC : ModuleCat R) (zt : PrimeSpectrum.Top R)
    (a : R) (v : MC) :
    a • (tilde.toStalk MC zt).hom v = (tilde.toStalk MC zt).hom (a • v) :=
  ((tilde.toStalk MC zt).hom.map_smul a v).symm

private lemma tilde_toStalk_smul {R : CommRingCat} (MC : ModuleCat R) (z : Spec R)
    (a : R) (v : MC) :
    specToStalk R z a • ((tilde.toStalk MC z).hom v : (tilde MC).presheaf.stalk z) =
      (tilde.toStalk MC z).hom (a • v) :=
  tilde_toStalk_smul_aux MC z a v

private lemma tilde_toStalk_sum {R : CommRingCat} (MC : ModuleCat R) (zt : PrimeSpectrum.Top R)
    {α : Type*} (s : Finset α) (h : α → MC) :
    ∑ i ∈ s, (tilde.toStalk MC zt).hom (h i) = (tilde.toStalk MC zt).hom (∑ i ∈ s, h i) :=
  (map_sum (tilde.toStalk MC zt).hom h s).symm

private lemma tilde_toStalk_lift {R : CommRingCat} (MC : ModuleCat R) (zt : PrimeSpectrum.Top R)
    {E : Type} [AddCommGroup E] [Module R E] (f₀ : MC →ₗ[R] E)
    (hE : ∀ s : zt.asIdeal.primeCompl, IsUnit ((algebraMap R (Module.End R E)) s.1)) :
    ∃ f : (tilde MC).presheaf.stalk zt → E,
      f 0 = 0 ∧
      (∀ x y, f (x + y) = f x + f y) ∧
      (∀ (a : R) (x : (tilde MC).presheaf.stalk zt), f (a • x) = a • f x) ∧
      (∀ v : MC, f ((tilde.toStalk MC zt).hom v) = f₀ v) ∧
      (∀ (g₁ g₂ : (tilde MC).presheaf.stalk zt → E),
        (∀ x y, g₁ (x + y) = g₁ x + g₁ y) →
        (∀ (a : R) x, g₁ (a • x) = a • g₁ x) →
        (∀ x y, g₂ (x + y) = g₂ x + g₂ y) →
        (∀ (a : R) x, g₂ (a • x) = a • g₂ x) →
        (∀ v : MC, g₁ ((tilde.toStalk MC zt).hom v) = g₂ ((tilde.toStalk MC zt).hom v)) →
        ∀ x, g₁ x = g₂ x) := by
  let e := IsLocalizedModule.lift zt.asIdeal.primeCompl (tilde.toStalk MC zt).hom f₀ hE
  refine ⟨e, e.map_zero, e.map_add, e.map_smul,
    IsLocalizedModule.lift_apply zt.asIdeal.primeCompl (tilde.toStalk MC zt).hom f₀ hE,
    fun g₁ g₂ ha₁ hs₁ ha₂ hs₂ hv x ↦ ?_⟩
  let L₁ : (tilde MC).presheaf.stalk zt →ₗ[R] E := ⟨⟨g₁, ha₁⟩, fun a y ↦ hs₁ a y⟩
  let L₂ : (tilde MC).presheaf.stalk zt →ₗ[R] E := ⟨⟨g₂, ha₂⟩, fun a y ↦ hs₂ a y⟩
  exact LinearMap.congr_fun
    (IsLocalizedModule.ext zt.asIdeal.primeCompl (tilde.toStalk MC zt).hom hE (LinearMap.ext hv) :
      L₁ = L₂) x

private lemma tilde_toStalk_ext_id {R : CommRingCat} (MC : ModuleCat R) (zt : PrimeSpectrum.Top R)
    (g : (tilde MC).presheaf.stalk zt → (tilde MC).presheaf.stalk zt)
    (ha : ∀ x y, g (x + y) = g x + g y)
    (hs : ∀ (a : R) x, g (a • x) = a • g x)
    (hv : ∀ v : MC, g ((tilde.toStalk MC zt).hom v) = (tilde.toStalk MC zt).hom v)
    (x : (tilde MC).presheaf.stalk zt) : g x = x := by
  let L : (tilde MC).presheaf.stalk zt →ₗ[R] (tilde MC).presheaf.stalk zt :=
    ⟨⟨g, ha⟩, fun a y ↦ hs a y⟩
  exact LinearMap.congr_fun
    (IsLocalizedModule.ext zt.asIdeal.primeCompl (tilde.toStalk MC zt).hom
      (fun s ↦ IsLocalizedModule.map_units (tilde.toStalk MC zt).hom s) (LinearMap.ext hv) :
      L = LinearMap.id) x

private lemma stalkEquiv_germ {Z Y : Scheme} (i : Z ⟶ Y) [IsClosedImmersion i]
    (M : Z.Modules) (z : Z) (U : Y.Opens) (hzU : i.base z ∈ U)
    (s : Γ((Scheme.Modules.pushforward i).obj M, U)) :
    pushforward_closedImmersion_stalkEquiv i M z
        (((Scheme.Modules.pushforward i).obj M).presheaf.germ U (i.base z) hzU s) =
      M.presheaf.germ (i ⁻¹ᵁ U) z hzU s :=
  TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i.base M.presheaf U z hzU s

private lemma stalkEquiv_pushforward_map_stalkₗ {Z Y : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {M : Z.Modules} (gM : M ⟶ M) (z : Z)
    (q₀ : ((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i.base z)) :
    pushforward_closedImmersion_stalkEquiv i M z
        (((Scheme.Modules.pushforward i).map gM).stalkₗ (i.base z) q₀) =
      gM.stalkₗ z (pushforward_closedImmersion_stalkEquiv i M z q₀) := by
  obtain ⟨U, hzU, s, rfl⟩ := ((Scheme.Modules.pushforward i).obj M).presheaf.exists_germ_eq q₀
  rw [Scheme.Modules.Hom.stalkₗ_germ, stalkEquiv_germ, stalkEquiv_germ,
    Scheme.Modules.pushforward_map_app]
  exact (Scheme.Modules.Hom.stalkₗ_germ gM (i ⁻¹ᵁ U) z hzU s).symm

private lemma tilde_map_stalkₗ_toStalk {R : CommRingCat.{0}} {MC : ModuleCat R} (f : MC ⟶ MC)
    (z : Spec R) (v : MC) :
    (tilde.map f).stalkₗ z ((tilde.toStalk MC z).hom v) = (tilde.toStalk MC z).hom (f.hom v) := by
  let s₀ : Γ(tilde MC, ⊤) := (tilde.toOpen MC ⊤).hom v
  let s₁ : Γ(tilde MC, ⊤) := (tilde.toOpen MC ⊤).hom (f.hom v)
  have h0 : ((tilde.toStalk MC z).hom v : (tilde MC).presheaf.stalk z) =
      (tilde MC).presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z) s₀ :=
    (tilde_germ_toOpen_eq_toStalk MC ⊤ z (TopologicalSpace.Opens.mem_top z) v).symm
  have h1 : (tilde.map f).app ⊤ s₀ = s₁ := ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) v
  have h2 : (tilde MC).presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z) s₁ =
      (tilde.toStalk MC z).hom (f.hom v) :=
    tilde_germ_toOpen_eq_toStalk MC ⊤ z (TopologicalSpace.Opens.mem_top z) (f.hom v)
  rw [h0, Scheme.Modules.Hom.stalkₗ_germ, h1, h2]

/-- Completed-stalk `Γ(Y, ⊤)`-linear `G`-equivariant splitting at any boundary point
`y ∈ Set.range iBdry.base`, given equivariant basis lifts `b : ι → Γ(ℰ, V)` on an open
neighborhood `V` of `Set.range iBdry.base`. -/
theorem hasCompletedStalkSplit_of_affine_section
    {Γ0 : Type} [CommRing Γ0] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of Γ0))
    (hsY_surj : Function.Surjective (sY.appTop.hom.comp (Scheme.ΓSpecIso (.of Γ0)).inv.hom))
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (orb : ι → κ)
    (iBdry : Spec (.of (κ → Γ0)) ⟶ Y) [IsClosedImmersion iBdry]
    (hiBdry : iBdry ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ Γ0)))
    {M : Type} [AddCommGroup M] [Module (κ → Γ0) M]
    (eM : M ≃+ (ι → Γ0))
    (heM_smul : ∀ (a : κ → Γ0) (v : M) (u : ι), eM (a • v) u = a (orb u) * eM v u)
    (V : Y.Opens) (hZV : Set.range iBdry.base ⊆ V)
    {G : Type*} [Group G] [MulAction G ι] (horb : ∀ (g : G) (u : ι), orb (g • u) = orb u)
    (sgn : G → ι → ℤ)
    {ℰ : Y.Modules} (ρℰ : G →* CategoryTheory.End ℰ)
    (ρM : G →* Module.End (κ → Γ0) M)
    (hρM : ∀ (g : G) (v : M) (u : ι), eM (ρM g v) u = sgn g u • eM v (g⁻¹ • u))
    (φ : ℰ ⟶ ConstTerm.cuspSkyscraperSheaf iBdry M)
    (b : ι → Γ(ℰ, V))
    (hb : ∀ u : ι, φ.app V (b u) =
      (tilde.toOpen (R := .of (κ → Γ0)) (ModuleCat.of (κ → Γ0) M) (iBdry ⁻¹ᵁ V)).hom
        (eM.symm (Pi.single u (1 : Γ0))))
    (hbG : ∀ (g : G) (u : ι), (ρℰ g).asHom.app V (b u) = sgn g (g • u) • b (g • u))
    (y : Y) (hy : y ∈ Set.range iBdry.base) :
    ConstTerm.HasCompletedStalkSplit ρℰ (ConstTerm.cuspSkyscraperAction iBdry ρM) φ y := by
  classical
  rcases hy with ⟨z, rfl⟩
  let R := CommRingCat.of (κ → Γ0)
  let zp : PrimeSpectrum (κ → Γ0) := z
  have : zp.asIdeal.IsPrime := zp.isPrime
  let MC := ModuleCat.of (κ → Γ0) M
  let TM := tilde (R := R) MC
  let 𝒬 := ConstTerm.cuspSkyscraperSheaf iBdry M
  let A := Y.presheaf.stalk (iBdry.base z)
  let B := (Spec R).presheaf.stalk z
  let Bp := (structurePresheafInCommRingCat (κ → Γ0)).stalk zp
  let π : A →+* B := (iBdry.stalkMap z).hom
  have hyV : iBdry.base z ∈ V := hZV ⟨z, rfl⟩
  obtain ⟨σ, hσ_loc, hπσ, hσ_fix⟩ := exists_stalkMap_section sY iBdry hiBdry z
  let τ : (κ → Γ0) →+* A := σ.comp (specToStalk R z)
  let E_τ := ResMod τ (ℰ.presheaf.stalk (iBdry.base z))
  let gb (u : ι) : ℰ.presheaf.stalk (iBdry.base z) := ℰ.presheaf.germ V (iBdry.base z) hyV (b u)
  let f₀ : M →ₗ[κ → Γ0] E_τ :=
    { toFun := fun v ↦ ∑ u : ι,
        τ (Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u)) • gb u
      map_add' := fun v₁ v₂ ↦ by
        change ∑ u : ι, τ (Pi.single (orb u) (eM (v₁ + v₂) u)) • gb u =
          (∑ u, τ (Pi.single (orb u) (eM v₁ u)) • gb u) +
            (∑ u, τ (Pi.single (orb u) (eM v₂ u)) • gb u)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_add, Pi.add_apply, Pi.single_add, map_add, add_smul]
      map_smul' := fun a v ↦ by
        rw [RingHom.id_apply]
        change ∑ u : ι, τ (Pi.single (orb u) (eM (a • v) u)) • gb u =
          τ a • ∑ u : ι, τ (Pi.single (orb u) (eM v u)) • gb u
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmul : Pi.single (M := fun _ ↦ Γ0) (orb u) (eM (a • v) u) =
            a * Pi.single (orb u) (eM v u) := by
          rw [heM_smul a v u]
          funext c; by_cases hc : c = orb u
          · subst hc; simp
          · simp [Pi.single_eq_of_ne hc]
        rw [hmul, map_mul, mul_smul] }
  let zt : PrimeSpectrum.Top (κ → Γ0) := z
  have hE_units : ∀ s : zt.asIdeal.primeCompl,
      IsUnit ((algebraMap (κ → Γ0) (Module.End (κ → Γ0) E_τ)) s.1) := fun s ↦ by
    have huB : IsUnit (specToStalk R z s.1) := IsLocalization.map_units Bp s
    have huA : IsUnit (τ s.1) := huB.map σ
    let u := huA.unit
    let invL : Module.End (κ → Γ0) E_τ :=
      { toFun := fun (x : ℰ.presheaf.stalk (iBdry.base z)) ↦ (↑u⁻¹ : A) • x
        map_add' := fun (x y : ℰ.presheaf.stalk (iBdry.base z)) ↦ smul_add (↑u⁻¹ : A) x y
        map_smul' := fun a (x : ℰ.presheaf.stalk (iBdry.base z)) ↦ by
          rw [RingHom.id_apply]; change (↑u⁻¹ : A) • (τ a • x) = τ a • ((↑u⁻¹ : A) • x)
          exact smul_comm _ _ _ }
    exact isUnit_iff_exists.mpr ⟨invL,
      LinearMap.ext fun (x : ℰ.presheaf.stalk (iBdry.base z)) ↦ by
        change (u : A) • ((↑u⁻¹ : A) • x) = x; rw [smul_smul, Units.mul_inv, one_smul],
      LinearMap.ext fun (x : ℰ.presheaf.stalk (iBdry.base z)) ↦ by
        change (↑u⁻¹ : A) • ((u : A) • x) = x; rw [smul_smul, Units.inv_mul, one_smul]⟩
  let toS : M → TM.presheaf.stalk z := fun v ↦ (tilde.toStalk (R := R) MC zt).hom v
  have htoS_smul : ∀ (a : κ → Γ0) (v : M), specToStalk R z a • toS v = toS (a • v) :=
    tilde_toStalk_smul (R := R) MC zt
  have htoS_sum : ∀ {α : Type} (s : Finset α) (h : α → M),
      ∑ i ∈ s, toS (h i) = toS (∑ i ∈ s, h i) :=
    fun s h ↦ tilde_toStalk_sum (R := R) MC zt s h
  obtain ⟨f_loc, hf_loc_zero, hf_loc_add, hf_loc_smul_raw, hf_loc_apply, hf_loc_ext⟩ :=
    tilde_toStalk_lift (R := R) MC zt f₀ hE_units
  let fE : TM.presheaf.stalk z → ℰ.presheaf.stalk (iBdry.base z) := f_loc
  have hfE_zero : fE 0 = 0 := hf_loc_zero
  have hfE_add : ∀ m₁ m₂, fE (m₁ + m₂) = fE m₁ + fE m₂ := hf_loc_add
  have hfE_smul_R : ∀ (a : κ → Γ0) (m : TM.presheaf.stalk z),
      fE (specToStalk R z a • m) = τ a • fE m := hf_loc_smul_raw
  have hfE_apply : ∀ v : M,
      fE (toS v) = ∑ u : ι, τ (Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u)) • gb u :=
    hf_loc_apply
  have hfE_B : ∀ (β : B) (m : TM.presheaf.stalk z),
      fE (β • m) = σ β • fE m := fun β m ↦ by
    let βp : Bp := β
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj zp.asIdeal.primeCompl βp
    have hrs' : β * specToStalk R z s.1 = specToStalk R z r := hrs
    have hs_unitB : IsUnit (specToStalk R z s.1) := IsLocalization.map_units Bp s
    have hs_unit : IsUnit (τ s.1) := hs_unitB.map σ
    have h1 : τ s.1 • fE (β • m) = fE (specToStalk R z s.1 • (β • m)) :=
      (hfE_smul_R s.1 (β • m)).symm
    have h2 : specToStalk R z s.1 • (β • m) = specToStalk R z r • m := by
      rw [smul_smul, mul_comm, hrs']
    have h4 : τ s.1 * σ β = τ r := by
      change σ (specToStalk R z s.1) * σ β = σ (specToStalk R z r)
      rw [← map_mul, mul_comm, hrs']
    have hmul : (hs_unit.unit : A) • fE (β • m) = (hs_unit.unit : A) • (σ β • fE m) := by
      change τ s.1 • fE (β • m) = τ s.1 • (σ β • fE m)
      rw [h1, h2, hfE_smul_R r m, smul_smul, h4]
    have hinv := congrArg ((↑hs_unit.unit⁻¹ : A) • ·) hmul
    rw [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hinv
    exact hinv
  let e_pf := pushforward_closedImmersion_stalkEquiv iBdry TM z
  have he_pf_zero : e_pf (0 : 𝒬.presheaf.stalk (iBdry.base z)) = 0 := map_zero e_pf
  have he_pf_add : ∀ q₁ q₂ : 𝒬.presheaf.stalk (iBdry.base z),
      e_pf (q₁ + q₂) = e_pf q₁ + e_pf q₂ := map_add e_pf
  have he_pf_sum : ∀ {α : Type} (s : Finset α) (h : α → 𝒬.presheaf.stalk (iBdry.base z)),
      e_pf (∑ i ∈ s, h i) = ∑ i ∈ s, e_pf (h i) := fun s h ↦ map_sum e_pf h s
  have he_pf_smul : ∀ (a : A) (q : 𝒬.presheaf.stalk (iBdry.base z)),
      e_pf (a • q) = π a • e_pf q := e_pf.map_smul
  have he_pf_germ : ∀ (U : Y.Opens) (hzU : iBdry.base z ∈ U) (s : Γ(𝒬, U)),
      e_pf (𝒬.presheaf.germ U (iBdry.base z) hzU s) = TM.presheaf.germ (iBdry ⁻¹ᵁ U) z hzU s :=
    stalkEquiv_germ iBdry TM z
  let s_stalk : 𝒬.presheaf.stalk (iBdry.base z) →+ ℰ.presheaf.stalk (iBdry.base z) :=
    { toFun := fun q ↦ fE (e_pf q)
      map_zero' := (congrArg fE he_pf_zero).trans hfE_zero
      map_add' := fun q₁ q₂ ↦ (congrArg fE (he_pf_add q₁ q₂)).trans (hfE_add _ _) }
  have hs_smul : ∀ (a : A) (q : 𝒬.presheaf.stalk (iBdry.base z)),
      s_stalk (a • q) = σ (π a) • s_stalk q := fun a q ↦ by
    change fE (e_pf (a • q)) = σ (π a) • fE (e_pf q)
    rw [he_pf_smul a q, hfE_B]
  let I := IsLocalRing.maximalIdeal A
  have hs_filt : ∀ (n : ℕ) (q : 𝒬.presheaf.stalk (iBdry.base z)),
      q ∈ (I ^ n • (⊤ : Submodule A _)) → s_stalk q ∈ (I ^ n • (⊤ : Submodule A _)) := by
    intro n q hq
    refine Submodule.smul_induction_on hq (fun a ha q _ ↦ ?_) (fun _ _ ihx ihy ↦ ?_)
    · rw [hs_smul a q]
      exact Submodule.smul_mem_smul
        (map_maximalIdeal_pow_le σ n (map_maximalIdeal_pow_le π n ha)) Submodule.mem_top
    · rw [map_add]; exact Submodule.add_mem _ ihx ihy
  have hs_inv : ∀ q : 𝒬.presheaf.stalk (iBdry.base z), φ.stalkₗ (iBdry.base z) (s_stalk q) = q := by
    intro q; apply e_pf.injective
    refine tilde_toStalk_ext_id (R := R) MC zt
      (fun m ↦ e_pf (φ.stalkₗ (iBdry.base z) (fE m)))
      (fun m₁ m₂ ↦ by rw [hfE_add, map_add, he_pf_add])
      (fun a m ↦ by
        change e_pf (φ.stalkₗ (iBdry.base z) (fE (specToStalk R z a • m))) =
          specToStalk R z a • e_pf (φ.stalkₗ (iBdry.base z) (fE m))
        rw [hfE_smul_R a m, map_smul, he_pf_smul,
          show π (τ a) = specToStalk R z a from RingHom.congr_fun hπσ _])
      (fun v ↦ ?_) (e_pf q)
    change e_pf (φ.stalkₗ (iBdry.base z) (fE (toS v))) = toS v
    rw [hfE_apply v, map_sum]
    have hterm : ∀ u : ι,
        e_pf (φ.stalkₗ (iBdry.base z)
            (τ (Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u)) • gb u)) =
          toS ((Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u) : κ → Γ0) •
            eM.symm (Pi.single u (1 : Γ0))) := fun u ↦ by
      let c : κ → Γ0 := Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u)
      have h1 : φ.stalkₗ (iBdry.base z) (τ c • gb u) =
          τ c • φ.stalkₗ (iBdry.base z) (gb u) :=
        map_smul (φ.stalkₗ (iBdry.base z)) (τ c) (gb u)
      have h2 : φ.stalkₗ (iBdry.base z) (gb u) =
          𝒬.presheaf.germ V (iBdry.base z) hyV (φ.app V (b u)) :=
        Scheme.Modules.Hom.stalkₗ_germ φ V (iBdry.base z) hyV (b u)
      have h3 : e_pf (φ.stalkₗ (iBdry.base z) (gb u)) = toS (eM.symm (Pi.single u (1 : Γ0))) :=
        (congrArg e_pf h2).trans ((he_pf_germ V hyV (φ.app V (b u))).trans
          ((congrArg (TM.presheaf.germ (iBdry ⁻¹ᵁ V) z hyV) (hb u)).trans
            (tilde_germ_toOpen_eq_toStalk (R := R) MC (iBdry ⁻¹ᵁ V) z hyV _)))
      have hπτ : π (τ c) = specToStalk R z c := RingHom.congr_fun hπσ (specToStalk R z c)
      exact (congrArg e_pf h1).trans
        ((he_pf_smul (τ c) _).trans ((congrArg₂ (· • ·) hπτ h3).trans (htoS_smul c _)))
    have hsum_v : (∑ u : ι, (Pi.single (M := fun _ ↦ Γ0) (orb u) (eM v u) : κ → Γ0) •
        eM.symm (Pi.single u (1 : Γ0))) = v := by
      apply eM.injective; funext w
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
      · rw [heM_smul, eM.apply_symm_apply]; simp
      · intro u _ huw; rw [heM_smul, eM.apply_symm_apply, Pi.single_eq_of_ne huw.symm, mul_zero]
      · intro hw; exact False.elim (hw (Finset.mem_univ w))
    exact (he_pf_sum Finset.univ _).trans
      ((Finset.sum_congr rfl fun u _ ↦ hterm u).trans
        ((htoS_sum Finset.univ _).trans (congrArg toS hsum_v)))
  have hs_G : ∀ (g : G) (q : 𝒬.presheaf.stalk (iBdry.base z)),
      s_stalk ((ConstTerm.cuspSkyscraperAction iBdry ρM g).asHom.stalkₗ (iBdry.base z) q) =
        (ρℰ g).asHom.stalkₗ (iBdry.base z) (s_stalk q) := by
    intro g q
    let gM : TM ⟶ TM := tilde.map (ModuleCat.ofHom (X := MC) (Y := MC) (ρM g))
    have hact_eq : (ConstTerm.cuspSkyscraperAction iBdry ρM g).asHom =
        (Scheme.Modules.pushforward iBdry).map gM := rfl
    change fE (e_pf ((ConstTerm.cuspSkyscraperAction iBdry ρM g).asHom.stalkₗ (iBdry.base z) q)) =
      (ρℰ g).asHom.stalkₗ (iBdry.base z) (fE (e_pf q))
    rw [hact_eq]
    refine (congrArg fE (stalkEquiv_pushforward_map_stalkₗ iBdry gM z q)).trans ?_
    refine hf_loc_ext
      (fun m ↦ fE (gM.stalkₗ z m))
      (fun m ↦ (ρℰ g).asHom.stalkₗ (iBdry.base z) (fE m))
      (fun m₁ m₂ ↦ by
        change fE (gM.stalkₗ z (m₁ + m₂)) = fE (gM.stalkₗ z m₁) + fE (gM.stalkₗ z m₂)
        rw [map_add, hfE_add])
      (fun a m ↦ by
        change fE (gM.stalkₗ z (specToStalk R z a • m)) = τ a • fE (gM.stalkₗ z m)
        rw [map_smul, hfE_smul_R])
      (fun m₁ m₂ ↦ by
        change (ρℰ g).asHom.stalkₗ _ (fE (m₁ + m₂)) =
          (ρℰ g).asHom.stalkₗ _ (fE m₁) + (ρℰ g).asHom.stalkₗ _ (fE m₂)
        rw [hfE_add, map_add])
      (fun a m ↦ by
        change (ρℰ g).asHom.stalkₗ _ (fE (specToStalk R z a • m)) =
          τ a • (ρℰ g).asHom.stalkₗ _ (fE m)
        rw [hfE_smul_R, map_smul])
      (fun v ↦ ?_) (e_pf q)
    have hgM_v : gM.stalkₗ z (toS v) = toS (ρM g v) :=
      tilde_map_stalkₗ_toStalk (R := R) (MC := MC)
        (ModuleCat.ofHom (X := MC) (Y := MC) (ρM g)) z v
    let lhs (u : ι) : ℰ.presheaf.stalk (iBdry.base z) :=
      τ (Pi.single (M := fun _ ↦ Γ0) (orb u) (eM (ρM g v) u)) • gb u
    let rhs (w : ι) : ℰ.presheaf.stalk (iBdry.base z) :=
      (ρℰ g).asHom.stalkₗ (iBdry.base z) (τ (Pi.single (M := fun _ ↦ Γ0) (orb w) (eM v w)) • gb w)
    have hL : fE (gM.stalkₗ z (toS v)) = ∑ u : ι, lhs u :=
      (congrArg fE hgM_v).trans (hfE_apply (ρM g v))
    have hR : (ρℰ g).asHom.stalkₗ (iBdry.base z) (fE (toS v)) = ∑ w : ι, rhs w :=
      (congrArg ((ρℰ g).asHom.stalkₗ (iBdry.base z)) (hfE_apply v)).trans
        (map_sum ((ρℰ g).asHom.stalkₗ (iBdry.base z)) _ Finset.univ)
    have hw_eq : ∀ w : ι, rhs w = lhs (g • w) := fun w ↦ by
      let c : κ → Γ0 := Pi.single (M := fun _ ↦ Γ0) (orb w) (eM v w)
      have hgb : (ρℰ g).asHom.stalkₗ (iBdry.base z) (gb w) = sgn g (g • w) • gb (g • w) :=
        (Scheme.Modules.Hom.stalkₗ_germ (ρℰ g).asHom V (iBdry.base z) hyV (b w)).trans
          ((congrArg (ℰ.presheaf.germ V (iBdry.base z) hyV) (hbG g w)).trans
            (map_zsmul (ℰ.presheaf.germ V (iBdry.base z) hyV).hom (sgn g (g • w)) (b (g • w))))
      have hc : Pi.single (M := fun _ ↦ Γ0) (orb (g • w)) (eM (ρM g v) (g • w)) =
          sgn g (g • w) • c := by
        rw [horb g w, hρM g v (g • w), inv_smul_smul, ← Pi.single_zsmul]
      change (ρℰ g).asHom.stalkₗ (iBdry.base z) (τ c • gb w) =
        τ (Pi.single (M := fun _ ↦ Γ0) (orb (g • w)) (eM (ρM g v) (g • w))) • gb (g • w)
      rw [map_smul, hgb, hc, map_zsmul, smul_assoc, smul_comm (τ c) (sgn g (g • w))]
    exact hL.trans ((Fintype.sum_equiv (MulAction.toPerm g) rhs lhs hw_eq).symm.trans hR.symm)
  refine ⟨adicMapOfAddHom I s_stalk hs_filt, fun a x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hsY_surj a
    let α : A := Y.presheaf.germ ⊤ (iBdry.base z) (TopologicalSpace.Opens.mem_top _)
      (sY.appTop ((Scheme.ΓSpecIso (.of Γ0)).inv r))
    have hα_smul : ∀ (N : Type) [AddCommGroup N] [Module A N] (t : AdicCompletion I N),
        globalToCompletedStalk Y (iBdry.base z)
          ((sY.appTop.hom.comp (Scheme.ΓSpecIso (.of Γ0)).inv.hom) r) • t = α • t :=
      fun N _ _ t ↦ algebraMap_smul (AdicCompletion I A) α t
    exact (congrArg (adicMapOfAddHom I s_stalk hs_filt) (hα_smul _ x)).trans
      ((adicMapOfAddHom_smul I s_stalk hs_filt α
        (fun q ↦ (hs_smul α q).trans (congrArg (· • s_stalk q) (hσ_fix r))) x).trans
        (hα_smul _ _).symm)
  · exact adicMapOfAddHom_comp_linear I s_stalk hs_filt s_stalk hs_filt
      ((ConstTerm.cuspSkyscraperAction iBdry ρM g).asHom.stalkₗ (iBdry.base z))
      ((ρℰ g).asHom.stalkₗ (iBdry.base z)) (hs_G g) x
  · exact adicMapOfAddHom_left_inv I s_stalk hs_filt (φ.stalkₗ (iBdry.base z)) hs_inv x

end Lib.HilbertModularForms.Silliman.DegreeOne
