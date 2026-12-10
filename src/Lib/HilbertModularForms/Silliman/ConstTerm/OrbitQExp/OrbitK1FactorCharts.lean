module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.MuLine
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondAlgebraicity
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Per-Factor Affine Coordinate Charts for `orbitK1Scheme`

For any `M : S7CommonGlobalModels P p m_aux hpm`, narrow class `c`, and
base point `τ_c : HilbertHalfSpace F`, builds:
1. `FactorUabChart M c τ_c`: affine open `W_Uab ⊆ (M.X c).U_ab` (from a basic open `D(r_C)` inside
   a Segre chart `W_C` on `M.C c`), with surjective `π_Uab : MvPolynomial ((Ω_c → T_c) ⊕ Unit) M.OGlob →+* Γ(U_ab, W_Uab)`
   evaluating on `(M.X c).ηU τ` to level-theta ratios and `(eval₂ M.ιO (abRatio τ) P_r)⁻¹`.
2. `FactorTorsChart M 𝔫 c uab t`: affine open `U_tors ⊆ rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)`
   over `uab.W_Uab`, with surjective `π_tors : MvPolynomial T_c Γ(U_ab, W_Uab) →+* Γ(rmMTorsion, U_tors)`
   evaluating on `rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ` to
   `rmLevelThetaCoord τ s (rmPeriodMap τ ![0, muTorsRep t']) / rmLevelThetaCoord τ s₀ (...)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section FactorCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Shorthand for level-`N₁ = r^i * r²` index type at narrow class `c`. -/
abbrev OrbitΩ (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) : Type :=
  RMLevelIndex (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1))

/-- Shorthand for base level-`N = r²` index type at narrow class `c`. -/
abbrev OrbitT (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) : Type :=
  RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)

/-- Level-theta product ratio at `(c, τ)` relative to denominator index `s₀ : OrbitΩ M c → OrbitT M c`. -/
def orbitAbRatio (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (s₀ : OrbitΩ M c → OrbitT M c) (τ : HilbertHalfSpace F) (g : OrbitΩ M c → OrbitT M c) : ℂ :=
  (∏ ω : OrbitΩ M c, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (g ω)
      (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω)) *
    (∏ ω : OrbitΩ M c, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ ω)
      (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω))⁻¹

/-- General-`m_aux` version of `expMap_torsIdxRep_muTorsToTorsIdx`. -/
lemma expMap_torsIdxRep_muTors (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    ((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))) =
      ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  refine (((M.X c).u τ).eq_zero_iff _).mp ?_
  rw [← map_sub, (M.X c).u_lattice τ]
  have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t)).choose_spec
  have hmem_z : ![(0 : F), muTorsRep t] ∈ torsSubmod P 𝔫 c := by
    rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.restrictScalars_mem, mem_polarizationLattice]
    have hm := muTorsRep_torsNorm_mem P 𝔫 c t
    change _ ∈ muTorsFracIdeal P c at hm; rw [muTorsFracIdeal] at hm; exact ⟨by simp, by simpa using hm⟩
  have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t], hmem_z⟩ : torsSubmod P 𝔫 c) =
      muTorsToTorsIdx P 𝔫 c t := by
    have hconv := congrArg (muTorsToTorsIdx P 𝔫 c) (muTorsRep_mk_sub_mem P 𝔫 c t)
    rwa [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
  have hsub : torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t] ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
    (Submodule.Quotient.eq ((Submodule.restrictScalars ℤ
      (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F))).submoduleOf (torsSubmod P 𝔫 c))).mp
        (hq.trans hmk.symm)
  exact ⟨_, neg_mem hsub, by rw [neg_sub]⟩

/-- General-`m_aux` affine chart on `(M.X c).U_ab.toScheme` containing `(M.X c).ηU τ_c`. -/
structure FactorUabChart (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (τ_c : HilbertHalfSpace F) where
  s₀ : OrbitΩ M c → OrbitT M c
  hs₀_ne : ∀ ω, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ_c (s₀ ω)
    (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ_c ω) ≠ 0
  P_r : MvPolynomial (OrbitΩ M c → OrbitT M c) M.OGlob
  hPr_ne : MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ_c) P_r ≠ 0
  W_Uab : (M.X c).U_ab.toScheme.Opens
  hW_Uab_aff : IsAffineOpen W_Uab
  hW_Uab_pt : LandsIn ((M.X c).ηU τ_c) W_Uab
  π_Uab : MvPolynomial ((OrbitΩ M c → OrbitT M c) ⊕ Unit) M.OGlob →+* Γ((M.X c).U_ab.toScheme, W_Uab)
  hπ_Uab_surj : Function.Surjective π_Uab
  hπ_Uab_C : ∀ o : M.OGlob, π_Uab (MvPolynomial.C o) =
    (((M.X c).U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_Uab (fun _ _ ↦ trivial))
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)
  hW_Uab_iff : ∀ τ : HilbertHalfSpace F,
    LandsIn ((M.X c).ηU τ) W_Uab ↔
      (∀ ω, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ ω)
        (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω) ≠ 0) ∧
      MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) P_r ≠ 0
  hπ_Uab_eval : ∀ (τ : HilbertHalfSpace F) (_ : LandsIn ((M.X c).ηU τ) W_Uab) (Q),
    ofSection (π_Uab Q) (.of ℂ) ((M.X c).ηU τ) =
      MvPolynomial.eval₂ M.ιO
        (Sum.elim (orbitAbRatio M c s₀ τ)
          (fun _ ↦ (MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) P_r)⁻¹)) Q

/-- Existence of `FactorUabChart M c τ_c` for ANY `τ_c : HilbertHalfSpace F`. -/
theorem exists_factorUabChart (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (τ_c : HilbertHalfSpace F) : Nonempty (FactorUabChart M c τ_c) := by
  classical
  let X := M.X c
  have hr1 : 1 < M.r c := by have := M.hr3 c; omega
  let s₀ : OrbitΩ M c → OrbitT M c := fun ω ↦
    (exists_rmLevelThetaCoord_apply_ne_zero (P.t c) (M.he c) odd_one (M.hr c) τ_c hr1
      (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ_c ω)).choose
  have hs₀_ne (ω : OrbitΩ M c) :=
    (exists_rmLevelThetaCoord_apply_ne_zero (P.t c) (M.he c) odd_one (M.hr c) τ_c hr1
      (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ_c ω)).choose_spec
  let L_pi := New.LineBundle.pi (levelCoordBundle (M.C c))
  let W_C := L_pi.opens s₀
  obtain ⟨hW_C, π_C, hπ_C_surj, hπ_C_base, hπ_C_eval⟩ :=
    (isProjEmbedding_pi_rmLevelCoordBundle (P.t c) (M.he c) odd_one (M.hr c) hr1 (M.i c) M.ιO (M.C c)).exists_affine_chart s₀
  have hcoords (τ : HilbertHalfSpace F) :
      L_pi.IsHomogeneousCoords ((M.C c).point τ).left
        (fun g ↦ ∏ ω : OrbitΩ M c, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (g ω)
          (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω)) :=
    New.LineBundle.IsHomogeneousCoords.pi fun ω ↦
      isHomogeneousCoords_rmLevelClosure_point (P.t c) (M.he c) odd_one (M.hr c) hr1 (M.i c) M.ιO (M.C c) τ ω
  have hWC_iff (τ : HilbertHalfSpace F) : LandsIn ((M.C c).point τ).left W_C ↔
      ∀ ω, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ ω)
        (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω) ≠ 0 := by
    rw [(hcoords τ).landsIn_iff_isUnit s₀, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact ⟨fun h ω ↦ h ω (Finset.mem_univ ω), fun h ω _ ↦ h ω⟩
  have hpt_WC : LandsIn ((M.C c).point τ_c).left W_C := (hWC_iff τ_c).mpr hs₀_ne
  have hpt_Uab : ((M.C c).point τ_c).left (IsLocalRing.closedPoint ℂ) ∈ X.U_ab := by
    have hη : (X.ηU τ_c ≫ X.U_ab.ι) (IsLocalRing.closedPoint ℂ) =
        ((M.C c).point τ_c).left (IsLocalRing.closedPoint ℂ) :=
      congrArg (fun f : Spec (.of ℂ) ⟶ (M.C c).scheme.left ↦ f (IsLocalRing.closedPoint ℂ)) (X.ηU_eq τ_c)
    rw [← hη]
    change X.U_ab.ι (X.ηU τ_c (IsLocalRing.closedPoint ℂ)) ∈ (X.U_ab : Set _)
    rw [← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  have hpt_inf : ((M.C c).point τ_c).left (IsLocalRing.closedPoint ℂ) ∈ W_C ⊓ X.U_ab :=
    ⟨hpt_WC trivial, hpt_Uab⟩
  obtain ⟨r_C, hr_le, hr_mem⟩ := hW_C.exists_basicOpen_le ⟨_, hpt_inf⟩ (hpt_WC trivial)
  obtain ⟨P_r, hP_r⟩ := hπ_C_surj r_C
  let V_C := (M.C c).scheme.left.basicOpen r_C
  have hV_C_le_W : V_C ≤ W_C := (M.C c).scheme.left.basicOpen_le r_C
  have hV_C_le_Uab : V_C ≤ X.U_ab := hr_le.trans inf_le_right
  have hV_C_aff : IsAffineOpen V_C := hW_C.basicOpen r_C
  let W_Uab : X.U_ab.toScheme.Opens := X.U_ab.ι ⁻¹ᵁ V_C
  have hW_Uab_aff : IsAffineOpen W_Uab :=
    hV_C_aff.preimage_of_isOpenImmersion X.U_ab.ι (by simpa [Scheme.Opens.opensRange_ι] using hV_C_le_Uab)
  have hV_C_img : X.U_ab.ι ''ᵁ W_Uab = V_C :=
    TopologicalSpace.Opens.ext (Set.image_preimage_eq_of_subset (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]; exact hV_C_le_Uab))
  have hπC_ev (τ : HilbertHalfSpace F) (hτ : LandsIn ((M.C c).point τ).left W_C)
      (Q : MvPolynomial (OrbitΩ M c → OrbitT M c) M.OGlob) :
      ofSection (π_C Q) (.of ℂ) ((M.C c).point τ).left =
        MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) Q := by
    rw [hπ_C_eval hτ Q]
    have hbase : (Spec.preimage (((M.C c).point τ).left ≫ (M.C c).scheme.hom)).hom = M.ιO := by
      rw [Over.w ((M.C c).point τ)]
      change (Spec.preimage (Spec.map (CommRingCat.ofHom M.ιO))).hom = M.ιO
      rw [Spec.preimage_map]; rfl
    rw [hbase, MvPolynomial.coe_eval₂Hom]
    refine congrArg (fun f ↦ MvPolynomial.eval₂ M.ιO f Q) (funext fun g ↦ ?_)
    have hu : IsUnit (∏ ω : OrbitΩ M c, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ ω)
        (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω)) :=
      ((hcoords τ).landsIn_iff_isUnit s₀).mp hτ
    simpa only [Ring.inverse_eq_inv', orbitAbRatio] using (hcoords τ).transition_eq_mul_inverse hu g
  let res_W : Γ((M.C c).scheme.left, W_C) →+* Γ(X.U_ab.toScheme, W_Uab) :=
    (X.U_ab.ι.appLE W_C W_Uab (fun x hx ↦ hV_C_le_W hx)).hom
  have : IsLocalization.Away r_C Γ((M.C c).scheme.left, V_C) := hW_C.isLocalization_basicOpen r_C
  let r_unit : Γ((M.C c).scheme.left, V_C)ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Γ((M.C c).scheme.left, V_C)) r_C).unit
  let eIso : Γ((M.C c).scheme.left, V_C) ≅ Γ(X.U_ab.toScheme, W_Uab) :=
    (M.C c).scheme.left.presheaf.mapIso (eqToIso hV_C_img).op ≪≫ X.U_ab.ι.appIso W_Uab
  have heIso_hom : eIso.hom = X.U_ab.ι.app V_C := by
    dsimp only [eIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE,
      show (eqToIso hV_C_img).op.hom = (homOfLE hV_C_img.le).op from rfl, Scheme.Hom.map_appLE]
  have hmap (x : Γ((M.C c).scheme.left, W_C)) :
      eIso.hom ((M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op x) = res_W x := by
    rw [heIso_hom, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
  let r_inv : Γ(X.U_ab.toScheme, W_Uab) := eIso.hom (r_unit⁻¹ : Γ((M.C c).scheme.left, V_C)ˣ)
  have hr_inv_mul : res_W r_C * r_inv = 1 := by
    have h1 : ((M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op r_C) *
        ((r_unit⁻¹ : Γ((M.C c).scheme.left, V_C)ˣ) : Γ((M.C c).scheme.left, V_C)) = 1 :=
      congrArg Units.val (mul_inv_cancel r_unit)
    have h3 := congrArg eIso.hom h1
    rw [map_mul, map_one, hmap r_C] at h3; exact h3
  have hπ_C_C (o : M.OGlob) : π_C (MvPolynomial.C o) =
      (M.C c).scheme.hom.appLE ⊤ W_C (fun _ _ ↦ trivial) ((Scheme.ΓSpecIso (.of M.OGlob)).inv o) := by
    have htop : IsAffineOpen (⊤ : (Spec (.of M.OGlob)).Opens) := isAffineOpen_top _
    have h1 := htop.SpecMap_appLE_fromSpec (M.C c).scheme.hom hW_C (fun _ _ ↦ trivial)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h1
    have h2 : Spec.map (CommRingCat.ofHom (π_C.comp MvPolynomial.C)) =
        Spec.map ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (M.C c).scheme.hom.appLE ⊤ W_C (fun _ _ ↦ trivial)) :=
      hπ_C_base.trans h1.symm
    exact ConcreteCategory.congr_hom (Spec.map_injective h2) o
  let baseHom : M.OGlob →+* Γ(X.U_ab.toScheme, W_Uab) :=
    (((X.U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_Uab (fun _ _ ↦ trivial)).hom).comp
      (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom
  let π_Uab : MvPolynomial ((OrbitΩ M c → OrbitT M c) ⊕ Unit) M.OGlob →+* Γ(X.U_ab.toScheme, W_Uab) :=
    MvPolynomial.eval₂Hom baseHom (Sum.elim (fun g ↦ res_W (π_C (MvPolynomial.X g))) (fun _ ↦ r_inv))
  have hπ_Uab_inl (Q : MvPolynomial (OrbitΩ M c → OrbitT M c) M.OGlob) :
      π_Uab (MvPolynomial.rename Sum.inl Q) = res_W (π_C Q) := by
    have h1 : π_Uab.comp (MvPolynomial.rename Sum.inl).toRingHom = res_W.comp π_C := by
      refine MvPolynomial.ringHom_ext (fun o ↦ ?_) (fun g ↦ ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, π_Uab, MvPolynomial.eval₂Hom_C, hπ_C_C o]
        change (X.U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_Uab (fun _ _ ↦ trivial)
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o) =
          ((M.C c).scheme.hom.appLE ⊤ W_C (fun _ _ ↦ trivial) ≫
            X.U_ab.ι.appLE W_C W_Uab (fun x hx ↦ hV_C_le_W hx))
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)
        exact congrArg (fun f ↦ f ((Scheme.ΓSpecIso (.of M.OGlob)).inv o))
          (Scheme.Hom.appLE_comp_appLE X.U_ab.ι (M.C c).scheme.hom ⊤ W_C W_Uab
            (fun _ _ ↦ trivial) (fun x hx ↦ hV_C_le_W hx)).symm
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, π_Uab, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    exact RingHom.congr_fun h1 Q
  have hπ_Uab_surj : Function.Surjective π_Uab := fun s ↦ by
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hloc⟩ := IsLocalization.surj (Submonoid.powers r_C) (eIso.inv s)
    obtain ⟨Q, hQ⟩ := hπ_C_surj a
    refine ⟨MvPolynomial.rename Sum.inl Q * MvPolynomial.X (Sum.inr ()) ^ k, ?_⟩
    rw [map_mul, map_pow, hπ_Uab_inl, hQ]
    have hloc' : eIso.inv s * (M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op (r_C ^ k) =
        (M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op a := hloc
    have hs_eq : s * res_W r_C ^ k = res_W a := by
      have h1 := congrArg eIso.hom hloc'
      rw [map_mul, Iso.inv_hom_id_apply, hmap (r_C ^ k), hmap a, map_pow] at h1; exact h1
    simp only [π_Uab, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    calc res_W a * r_inv ^ k = s * res_W r_C ^ k * r_inv ^ k := by rw [← hs_eq]
      _ = s * (res_W r_C * r_inv) ^ k := by ring
      _ = s := by rw [hr_inv_mul, one_pow]; exact mul_one s
  have hW_Uab_iff (τ : HilbertHalfSpace F) : LandsIn (X.ηU τ) W_Uab ↔
      (∀ ω, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ ω)
        (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω) ≠ 0) ∧
      MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) P_r ≠ 0 := by
    have h1 : LandsIn (X.ηU τ) W_Uab ↔ LandsIn ((M.C c).point τ).left V_C := by
      rw [← X.ηU_eq τ, landsIn_preimage]
    rw [h1]
    constructor
    · intro hV
      have hW : LandsIn ((M.C c).point τ).left W_C := hV.mono hV_C_le_W
      have hu : IsUnit (ofSection r_C (.of ℂ) ((M.C c).point τ).left) := (landsIn_basicOpen hW r_C).1 hV
      rw [← hP_r, hπC_ev τ hW P_r] at hu
      exact ⟨(hWC_iff τ).mp hW, hu.ne_zero⟩
    · rintro ⟨hω, hPr⟩
      have hW : LandsIn ((M.C c).point τ).left W_C := (hWC_iff τ).mpr hω
      refine (landsIn_basicOpen hW r_C).2 ?_
      rw [← hP_r, hπC_ev τ hW P_r]; exact hPr.isUnit
  have hW_Uab_pt : LandsIn (X.ηU τ_c) W_Uab := by
    rw [show W_Uab = X.U_ab.ι ⁻¹ᵁ V_C from rfl, landsIn_preimage, X.ηU_eq τ_c]
    intro z _; rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]; exact hr_mem
  have hPr_ne : MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ_c) P_r ≠ 0 :=
    ((hW_Uab_iff τ_c).mp hW_Uab_pt).2
  have hπ_Uab_eval (τ : HilbertHalfSpace F) (hlands : LandsIn (X.ηU τ) W_Uab) (Q) :
      ofSection (π_Uab Q) (.of ℂ) (X.ηU τ) = MvPolynomial.eval₂ M.ιO
        (Sum.elim (orbitAbRatio M c s₀ τ)
          (fun _ ↦ (MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) P_r)⁻¹)) Q := by
    have hW : LandsIn ((M.C c).point τ).left W_C := by
      have h1 : LandsIn (X.ηU τ ≫ X.U_ab.ι) V_C := landsIn_preimage.1 hlands
      rw [X.ηU_eq τ] at h1; exact h1.mono hV_C_le_W
    have hres_ev (a : Γ((M.C c).scheme.left, W_C)) :
        ofSection (res_W a) (.of ℂ) (X.ηU τ) = ofSection a (.of ℂ) ((M.C c).point τ).left := by
      rw [← X.ηU_eq τ]; exact ofSection_appLE X.U_ab.ι _ a hlands
    have hring : (evalAtComplexPoint (X.ηU τ) hlands).comp π_Uab =
        MvPolynomial.eval₂Hom M.ιO (Sum.elim (orbitAbRatio M c s₀ τ)
          (fun _ ↦ (MvPolynomial.eval₂ M.ιO (orbitAbRatio M c s₀ τ) P_r)⁻¹)) := by
      refine MvPolynomial.ringHom_ext (fun o ↦ ?_) (fun k ↦ ?_)
      · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        change ofSection ((X.U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_Uab (fun _ _ ↦ trivial)
          ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)) (.of ℂ) (X.ηU τ) = M.ιO o
        rw [ofSection_appLE (X.U_ab.ι ≫ (M.C c).scheme.hom) (U := ⊤) (fun _ _ ↦ trivial) _ hlands,
          ← Category.assoc, X.ηU_eq τ, Over.w ((M.C c).point τ)]
        change ofSection ((Scheme.ΓSpecIso (.of M.OGlob)).inv o) (.of ℂ) (Spec.map (CommRingCat.ofHom M.ιO)) = M.ιO o
        have hsp : Spec.map (CommRingCat.ofHom M.ιO) =
            Spec.map ((Scheme.ΓSpecIso (.of M.OGlob)).hom ≫ CommRingCat.ofHom M.ιO) ≫
              (isAffineOpen_top (Spec (.of M.OGlob))).fromSpec := by
          rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        rw [hsp, ofSection_map_fromSpec]
        exact congrArg M.ιO ((Scheme.ΓSpecIso (.of M.OGlob)).inv_hom_id_apply o)
      · rcases k with g | ⟨⟩
        · simp only [RingHom.comp_apply, π_Uab, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
          change ofSection (res_W (π_C (MvPolynomial.X g))) (.of ℂ) (X.ηU τ) = _
          rw [hres_ev, hπC_ev τ hW, MvPolynomial.eval₂_X]
        · simp only [RingHom.comp_apply, π_Uab, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
          change ofSection r_inv (.of ℂ) (X.ηU τ) = _
          have h1 : ofSection (res_W r_C) (.of ℂ) (X.ηU τ) * ofSection r_inv (.of ℂ) (X.ηU τ) = 1 := by
            change evalAtComplexPoint (X.ηU τ) hlands (res_W r_C) *
              evalAtComplexPoint (X.ηU τ) hlands r_inv = 1
            rw [← map_mul, hr_inv_mul, map_one]
          rw [hres_ev, ← hP_r, hπC_ev τ hW P_r] at h1
          exact eq_inv_of_mul_eq_one_right h1
    exact RingHom.congr_fun hring Q
  exact ⟨⟨s₀, hs₀_ne, P_r, hPr_ne, W_Uab, hW_Uab_aff, hW_Uab_pt, π_Uab, hπ_Uab_surj,
    fun o ↦ MvPolynomial.eval₂Hom_C _ _ o, hW_Uab_iff, hπ_Uab_eval⟩⟩

end FactorCharts

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
