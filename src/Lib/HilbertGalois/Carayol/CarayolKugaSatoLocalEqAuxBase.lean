module

public import Lib.General.Geometry.SerreTheorem
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqLie
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Mathlib.Algebra.DualNumber
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux1
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.HilbertGalois.Carayol.CarayolTangentStep2Aux1
import Lib.HilbertGalois.Carayol.CarayolTangentStep2Aux2
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Base pullback and rank-1 Lie line for local equivalence

1. `carayolLevelCover_gbcIso`: canonical `𝒪`-equivariant `𝓞 E`-linear isomorphism
   `y.groupScheme ≅ (y ≫ L.π_base).groupScheme` over any base `T`.
2. `carayolLevelCover_base_isLieLine`: pulls `y` down along `L.π_base` to `pkg.G.base`, builds the
   rank-1 Morita Lie line on `y.groupScheme`, and transports `carayol_morita_etale_away_from_u`
   to `x₀_Y.groupScheme`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder DualNumber Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GbcAndLieLine

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

/-- Canonical `𝓞 E`-linear, `𝒪`-equivariant isomorphism `y.groupScheme ≅ (y ≫ L.π_base).groupScheme`
across `L.h_gbc`. -/
def carayolLevelCover_gbcIso (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {T : Scheme} (y : letI := pkg.hfinJ; letI := pkg.hModI; CarayolThetaObject L.toThetaFamily T) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let x_base : CarayolThetaObject pkg.X T := y ≫ L.π_base
    { e : y.groupScheme ≅ x_base.groupScheme //
      New.IsLinear (R := 𝓞 (cmCompositum F d)) e.hom ∧
      New.IsLinear (R := 𝓞 (cmCompositum F d)) e.inv ∧
      ∀ q : 𝒪.carrier,
        CarayolThetaObject.quatAct (X := L.toThetaFamily) y q ≫ e.hom =
          e.hom ≫ CarayolThetaObject.quatAct (X := pkg.X) x_base q } := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let E := cmCompositum F d
  let x_base : CarayolThetaObject pkg.X T := y ≫ L.π_base
  let toBaseAb' : (Over.map L.π_base).obj L.toThetaFamily.total ⟶ pkg.X.total := L.toBaseAb
  let h_gbc' : New.IsGroupBaseChange L.π_base toBaseAb' := L.h_gbc
  let toX (W : Over T) (w : W ⟶ y.groupScheme) : W ⟶ x_base.groupScheme :=
    x_base.isGroupBaseChange.pointEquiv.symm
      (Over.homMk ((y.isGroupBaseChange.pointEquiv w).left ≫ toBaseAb'.left) (by
        rw [Category.assoc, toBaseAb'.w]
        dsimp [Over.map]
        rw [← Category.assoc, (y.isGroupBaseChange.pointEquiv w).w]
        simp [x_base, Category.assoc]))
  have htoX_eq {W : Over T} (w : W ⟶ y.groupScheme) :
      (x_base.isGroupBaseChange.pointEquiv (toX W w)).left =
        (y.isGroupBaseChange.pointEquiv w).left ≫ toBaseAb'.left :=
    congrArg CommaMorphism.left (x_base.isGroupBaseChange.pointEquiv.apply_symm_apply _)
  let fromX (W : Over T) (u : W ⟶ x_base.groupScheme) : W ⟶ y.groupScheme :=
    let lift_left : ((Over.map y).obj W).left ⟶ L.toThetaFamily.total.left :=
      h_gbc'.isPullback.lift (x_base.isGroupBaseChange.pointEquiv u).left (W.hom ≫ y)
        (by rw [Category.assoc]; exact (x_base.isGroupBaseChange.pointEquiv u).w)
    y.isGroupBaseChange.pointEquiv.symm (Over.homMk lift_left
      (h_gbc'.isPullback.lift_snd _ _ _))
  have hfromX_eq {W : Over T} (u : W ⟶ x_base.groupScheme) :
      (y.isGroupBaseChange.pointEquiv (fromX W u)).left ≫ toBaseAb'.left =
        (x_base.isGroupBaseChange.pointEquiv u).left := by
    dsimp only [fromX]
    rw [y.isGroupBaseChange.pointEquiv.apply_symm_apply]
    exact h_gbc'.isPullback.lift_fst _ _ _
  let hom : y.groupScheme ⟶ x_base.groupScheme := toX y.groupScheme (𝟙 _)
  let inv : x_base.groupScheme ⟶ y.groupScheme := fromX x_base.groupScheme (𝟙 _)
  have hcomp_hom {W : Over T} (w : W ⟶ y.groupScheme) : w ≫ hom = toX W w := by
    apply x_base.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    have h1 : (x_base.isGroupBaseChange.pointEquiv (w ≫ hom)).left =
        w.left ≫ (x_base.isGroupBaseChange.pointEquiv hom).left := by
      rw [x_base.isGroupBaseChange.pointEquiv_apply, x_base.isGroupBaseChange.pointEquiv_apply,
        Functor.map_comp, Category.assoc]; rfl
    have h2 : (y.isGroupBaseChange.pointEquiv w).left =
        w.left ≫ (y.isGroupBaseChange.pointEquiv (𝟙 _)).left := by
      rw [y.isGroupBaseChange.pointEquiv_apply, y.isGroupBaseChange.pointEquiv_apply,
        CategoryTheory.Functor.map_id, Category.id_comp]; rfl
    rw [h1, show hom = toX y.groupScheme (𝟙 _) from rfl, htoX_eq (𝟙 _), htoX_eq w, ← Category.assoc, h2]
  have hcomp_inv {W : Over T} (u : W ⟶ x_base.groupScheme) : u ≫ inv = fromX W u := by
    apply y.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    apply h_gbc'.isPullback.hom_ext
    · have h1 : (y.isGroupBaseChange.pointEquiv (u ≫ inv)).left =
          u.left ≫ (y.isGroupBaseChange.pointEquiv inv).left := by
        rw [y.isGroupBaseChange.pointEquiv_apply, y.isGroupBaseChange.pointEquiv_apply,
          Functor.map_comp, Category.assoc]; rfl
      have h2 : (x_base.isGroupBaseChange.pointEquiv u).left =
          u.left ≫ (x_base.isGroupBaseChange.pointEquiv (𝟙 _)).left := by
        rw [x_base.isGroupBaseChange.pointEquiv_apply, x_base.isGroupBaseChange.pointEquiv_apply,
          CategoryTheory.Functor.map_id, Category.id_comp]; rfl
      rw [h1, Category.assoc, show inv = fromX x_base.groupScheme (𝟙 _) from rfl,
        hfromX_eq (𝟙 _), hfromX_eq u, h2]
    · rw [(y.isGroupBaseChange.pointEquiv (u ≫ inv)).w,
        (y.isGroupBaseChange.pointEquiv (fromX W u)).w]
  have h_lr (W : Over T) (w : W ⟶ y.groupScheme) : fromX W (toX W w) = w := by
    apply y.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext; apply h_gbc'.isPullback.hom_ext
    · exact (hfromX_eq (toX W w)).trans (htoX_eq w)
    · rw [(y.isGroupBaseChange.pointEquiv _).w, (y.isGroupBaseChange.pointEquiv w).w]
  have h_rl (W : Over T) (u : W ⟶ x_base.groupScheme) : toX W (fromX W u) = u := by
    apply x_base.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext; rw [htoX_eq, hfromX_eq]
  let e : y.groupScheme ≅ x_base.groupScheme :=
    { hom := hom, inv := inv
      hom_inv_id := (hcomp_inv hom).trans (h_lr y.groupScheme (𝟙 _))
      inv_hom_id := (hcomp_hom inv).trans (h_rl x_base.groupScheme (𝟙 _)) }
  let iW (W : Over T) : (Over.map x_base).obj W ≅ (Over.map L.π_base).obj ((Over.map y).obj W) :=
    Over.isoMk (Iso.refl W.left) (by simp [x_base])
  have htoX_iso {W : Over T} (w : W ⟶ y.groupScheme) :
      toX W w = x_base.isGroupBaseChange.pointEquiv.symm
        ((iW W).hom ≫ h_gbc'.pointEquiv (y.isGroupBaseChange.pointEquiv w)) := by
    apply x_base.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    rw [htoX_eq, x_base.isGroupBaseChange.pointEquiv.apply_symm_apply]
    erw [Over.comp_left, h_gbc'.pointEquiv_apply, Over.comp_left]
    simp [iW, y.isGroupBaseChange.pointEquiv_apply]
  have hadd_hom {W : Over T} (w₁ w₂ : W ⟶ y.groupScheme) : (w₁ + w₂) ≫ hom = w₁ ≫ hom + w₂ ≫ hom := by
    rw [hcomp_hom, hcomp_hom, hcomp_hom, htoX_iso, htoX_iso, htoX_iso,
      y.isGroupBaseChange.pointEquiv.map_add,
      h_gbc'.pointEquiv.map_add (y.isGroupBaseChange.pointEquiv w₁) (y.isGroupBaseChange.pointEquiv w₂),
      New.comp_add, x_base.isGroupBaseChange.pointEquiv.symm.map_add]
  have hlin_hom : New.IsLinear (R := 𝓞 E) e.hom :=
    { toIsAddMonHom := New.isAdditive_of_universal (hadd_hom _ _)
      smul_id_comp := fun c ↦ by
        rw [hcomp_hom (c • 𝟙 _)]; change toX y.groupScheme (c • 𝟙 _) = c • toX y.groupScheme (𝟙 _)
        rw [htoX_iso, htoX_iso, y.isGroupBaseChange.pointEquiv.map_smul,
          h_gbc'.pointEquiv.map_smul c (y.isGroupBaseChange.pointEquiv (𝟙 _)),
          New.ModuleObj.comp_smul, x_base.isGroupBaseChange.pointEquiv.symm.map_smul] }
  haveI : Mono e.hom := ⟨fun _ _ h ↦ by simpa [Category.assoc, e.hom_inv_id] using congrArg (· ≫ e.inv) h⟩
  haveI : IsAddMonHom e.hom := hlin_hom.toIsAddMonHom
  have hadd_inv {W : Over T} (u₁ u₂ : W ⟶ x_base.groupScheme) : (u₁ + u₂) ≫ inv = u₁ ≫ inv + u₂ ≫ inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, show inv ≫ e.hom = 𝟙 _ from e.inv_hom_id, Category.comp_id,
      AddMonObj.add_comp (g := e.hom), Category.assoc, Category.assoc,
      show inv ≫ e.hom = 𝟙 _ from e.inv_hom_id, Category.comp_id, Category.comp_id]
  have hlin_inv : New.IsLinear (R := 𝓞 E) e.inv :=
    { toIsAddMonHom := New.isAdditive_of_universal (hadd_inv _ _)
      smul_id_comp := fun c ↦ by
        apply (cancel_mono e.hom).mp
        rw [Category.assoc, e.inv_hom_id, Category.comp_id, hlin_hom.smul_comp, e.inv_hom_id] }
  have hquat (q : 𝒪.carrier) :
      CarayolThetaObject.quatAct (X := L.toThetaFamily) y q ≫ e.hom =
        e.hom ≫ CarayolThetaObject.quatAct (X := pkg.X) x_base q := by
    rw [hcomp_hom]
    apply x_base.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    have h_lhs : (x_base.isGroupBaseChange.pointEquiv
        (toX y.groupScheme (CarayolThetaObject.quatAct (X := L.toThetaFamily) y q))).left =
        (y.isGroupBaseChange.pointEquiv (𝟙 y.groupScheme ≫
          CarayolThetaObject.quatAct (X := L.toThetaFamily) y q)).left ≫ toBaseAb'.left := by
      rw [Category.id_comp]; exact htoX_eq _
    have h_rhs : (x_base.isGroupBaseChange.pointEquiv
        (e.hom ≫ CarayolThetaObject.quatAct (X := pkg.X) x_base q)).left =
        (y.isGroupBaseChange.pointEquiv (𝟙 y.groupScheme)).left ≫
          toBaseAb'.left ≫ (pkg.X.quatAct q).left := by
      rw [CarayolThetaObject.pointEquiv_quatAct (x := x_base), Over.comp_left,
        show e.hom = toX y.groupScheme (𝟙 _) from rfl, htoX_eq, Category.assoc]
    rw [h_lhs, h_rhs, CarayolThetaObject.pointEquiv_quatAct (x := y), Over.comp_left,
      Category.assoc]
    have hq_left : (L.toThetaFamily.quatAct q).left ≫ toBaseAb'.left =
        toBaseAb'.left ≫ (pkg.X.quatAct q).left :=
      congrArg CommaMorphism.left (h_gbc'.pointEquiv.apply_symm_apply _)
    rw [hq_left]
  exact ⟨e, hlin_hom, hlin_inv, hquat⟩

/-- Pulls `y` on `L.G_Y.base` down along `L.π_base` to `pkg.G.base`, constructs the rank-1 Morita
Lie line on `y.groupScheme`, and proves `carayol_morita_etale_away_from_u` on `x₀_Y.groupScheme`. -/
theorem carayolLevelCover_base_isLieLine (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {v : Valuation ℂ NNReal} (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
    (hy_gen : New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
    {x₀ : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
    (hx₀ : New.specMap (IsLocalRing.residue v.valuationSubring) ≫ y = x₀)
    (w : New.FinPlace (cmCompositum F d)) {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    [CharP (ResidueField v.valuationSubring) p] {b₀ : ℤ}
    (U : CarayolLocalMatrixUnits 𝒪 (w.below F))
    {ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring}
    (hx₀_base : (Spec.preimage (x₀ ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))).hom = ρ₀_k)
    (hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
    (hb_ρk : ρ₀_k (carayolHalfInt F d - b₀) = 0)
    (hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) pkg.hw)
      (star (carayolHalfInt F d) - carayolHalfInt F d))) :
    let _ := pkg.hfinJ; let _ := pkg.hModI
    let k := ResidueField v.valuationSubring
    (∃ L_Y : k →+ (New.specOver v.valuationSubring (DualNumber k) ⟶ y.groupScheme),
      CarayolMoritaIsLieLine (CarayolThetaObject.quatAct (X := L.toThetaFamily) y) U.q₁₁ ρ₀_k b₀ L_Y) ∧
    (∀ {B : Type} [CommRing B] [IsNoetherianRing B] [Algebra k B] {m_frob : ℕ} {e_u : 𝓞 F},
      ρ₀_k (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u) ≠ 0 →
      ∀ u_J : New.specOver k B ⟶ x₀.groupScheme,
      ((p : 𝓞 (cmCompositum F d)) ^ N) • u_J = 0 →
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) ^ N • u_J = 0 →
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u • u_J = 0 →
      New.Variety.absFrobenius (k := k) (l := p) m_frob (New.specOver k B) ≫ u_J.left =
        New.Variety.absFrobenius (k := k) (l := p) m_frob (New.specOver k B) ≫
          (0 : New.specOver k B ⟶ x₀.groupScheme).left →
      u_J = 0) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let _ := pkg.hι_fin
  let E := cmCompositum F d; let β := carayolHalfInt F d
  let V := v.valuationSubring; let k := ResidueField V
  let e₀ := Classical.choice hindef.1
  let z_c := carayolCanonZ hindef d (e₀ := e₀) g z
  let x_base : CarayolThetaObject pkg.X (Spec (CommRingCat.of V)) := y ≫ L.π_base
  let x₀_base : CarayolThetaObject pkg.X (Spec (CommRingCat.of k)) := x₀ ≫ L.π_base
  have hx_base : New.specMap (IsLocalRing.residue V) ≫ x_base = x₀_base := by
    rw [← Category.assoc, hx₀]
  have h_over_comp : x₀_base ≫ pkg.G.base.hom ≫ New.specMap (algebraMap (𝓞 E) _) =
      x₀ ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 E) _) := by
    change (x₀ ≫ L.π_base) ≫ (pkg.G.base.hom ≫ New.specMap (algebraMap (𝓞 E) _)) = _
    rw [Category.assoc, ← Category.assoc L.π_base, L.hπ_base_hom, Category.assoc]
    change x₀ ≫ L.G_Y.base.hom ≫ (New.specMap _ ≫ New.specMap _) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hx₀_base_ring : (Spec.preimage (x₀_base ≫ pkg.G.base.hom ≫ New.specMap (algebraMap (𝓞 E) _))).hom = ρ₀_k := by
    rw [h_over_comp]; exact hx₀_base
  have hα_base : New.specMap V.subtype ≫ x_base = pkg.G.complexPts (pkg.hκ.symm.mp (g, z_c)) := by
    change (New.ValuativeArc.genericPt (O := V) ≫ y) ≫ L.π_base = _
    rw [hy_gen]; exact L.hπ_pts (g, z_c)
  have hlat_all (n : carayolSimilAdelic D d × UpperHalfPlane) :
      New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b _ _
  let _ (i : pkg.ι) := hlat_all (pkg.j i); let _ := hlat_all (g, z_c)
  have h_hol_pt (g' : carayolSimilAdelic D d) (z' : UpperHalfPlane) :
      New.HolomorphicAt (fun w' ↦ (pkg.e (pkg.hκ.symm.mp (g', z')) w').left) 0 := by
    have hcomp := ((pkg.h_hol g' z').2 0).comp (g := fun w' : carayolTangentSpace F ↦ ((z' : ℂ), w'))
      (analyticAt_const.prod analyticAt_id)
    simpa [z'.im_pos, Prod.mk.eta] using hcomp
  let R_τ := TrivSqZeroExt k (Module.Dual k (Fin 2 → k))
  let τ_k : CarayolThetaObject pkg.X (Spec (CommRingCat.of R_τ)) := New.specMap (algebraMap k R_τ) ≫ x₀_base
  have hred_k : New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ τ_k = x₀_base := by
    change (New.specMap _ ≫ New.specMap _) ≫ x₀_base = x₀_base
    rw [New.specMap, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : RingHom.comp (TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom (algebraMap k R_τ) =
        RingHom.id k := RingHom.ext fun _ ↦ rfl
    rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  obtain ⟨P⟩ := carayol_step2_proj_setup pkg.X pkg.h_dense (fun i ↦ pkg.h_over _)
    (fun i ↦ (pkg.j i).2) (fun i ↦ pkg.e (pkg.hκ.symm.mp (pkg.j i)))
    (fun i u ↦ by simpa [Equiv.apply_symm_apply] using pkg.he_ker (pkg.hκ.symm.mp (pkg.j i)) u)
    (fun i c u ↦ by simpa [Equiv.apply_symm_apply] using pkg.he_smul (pkg.hκ.symm.mp (pkg.j i)) c u)
    (fun i ↦ h_hol_pt (pkg.j i).1 (pkg.j i).2) hα_base (pkg.h_over _) z_c
    (pkg.e (pkg.hκ.symm.mp (g, z_c)))
    (fun u ↦ by simpa [Equiv.apply_symm_apply] using pkg.he_ker (pkg.hκ.symm.mp (g, z_c)) u)
    (fun c u ↦ by simpa [Equiv.apply_symm_apply] using pkg.he_smul (pkg.hκ.symm.mp (g, z_c)) c u)
    (h_hol_pt g z_c) hstar_unit (RingHom.id k) x₀_base
    (by simp only [New.specMap, CommRingCat.ofHom_id, Spec.map_id]; rw [Category.id_comp]; exact hx_base.symm)
    τ_k hred_k
  let _ := P.hB_M_local
  obtain ⟨Q⟩ := carayol_step2_morita_setup pkg.X w U b₀ x₀_base ρ₀_k hx₀_base_ring hker_ρk hb_ρk τ_k
    (Category.assoc _ _ _) P.hmD_add P.hmD_mul P.hmD_one P.hmD_int P.hcomm_M P.hmE_add P.hmE_mul
    P.hmE_one P.hφ_τ P.hφ_k_eq (P.hρ_M_def ▸ P.hu_M) (P.hρ_M_def ▸ P.hP_E_M_def) P.hP_E_idem
    (P.hρ_M_def ▸ P.hmE_im_eig_M) P.h_finrank_PE_k
  let fst_k : R_τ →+* k := (TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom
  have hfst_comp (x : P.B_M) : fst_k (P.φ_τ.hom x) = P.φ_k.hom x := by rw [P.hφ_k_eq]; rfl
  let X₁₀ := fst_k ∘ Q.X₁; let ξ₁₀ := fst_k ∘ Q.ξ₁'
  have hX₁₀_unit : IsUnit (X₁₀ Q.k₁) := Q.hk₁_unit.map fst_k
  have hmD_q11_X₁₀ : Q.mD_k U.q₁₁ *ᵥ X₁₀ = X₁₀ := by
    have h0 := carayol_memQuatOrderIdeal_mul_P_eq_zero ρ₀_k Q.h_u_kill_k Q.mE_k Q.mD_k
      (fun q₁ q₂ ↦ by simp [Q.hmD_k_def, P.hmD_add, Matrix.map_add])
      (fun q₁ q₂ ↦ by simp only [Q.hmD_k_def]; rw [P.hmD_mul, Matrix.map_mul])
      (fun a ↦ by simp only [Q.hmD_k_def, Q.hmE_k_def]; rw [P.hmD_int]) Q.hP_eig_k Q.h_comm_PE_k U.idem₁₁
    have h_sub : Q.mD_k (U.q₁₁ * U.q₁₁ - U.q₁₁) = Q.mD_k U.q₁₁ * Q.mD_k U.q₁₁ - Q.mD_k U.q₁₁ := by
      let mdAdd : 𝒪.carrier →+ Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k :=
        AddMonoidHom.mk' Q.mD_k (fun q₁ q₂ ↦ by simp [Q.hmD_k_def, P.hmD_add, Matrix.map_add])
      change mdAdd (U.q₁₁ * U.q₁₁ - U.q₁₁) = _; rw [mdAdd.map_sub]
      change Q.mD_k (U.q₁₁ * U.q₁₁) - Q.mD_k U.q₁₁ = _
      simp only [Q.hmD_k_def]; rw [P.hmD_mul, Matrix.map_mul]
    rw [h_sub, sub_mul, sub_eq_zero] at h0
    have h1 : Q.mD_k U.q₁₁ * Q.E₁_k = Q.E₁_k := by rw [Q.hE₁_k_def, ← Matrix.mul_assoc, h0]
    have hE₁_k_fix : Q.E₁_k *ᵥ X₁₀ = X₁₀ := Q.hE₁_k_fix
    rw [← hE₁_k_fix, Matrix.mulVec_mulVec, h1, hE₁_k_fix]
  have heig₁_k (a : 𝓞 E) : Q.mE_k a *ᵥ X₁₀ = ρ₀_k a • X₁₀ := by
    have h1 := congrArg (fun v ↦ fst_k ∘ v) (Q.heig₁_τ a)
    have hρ : fst_k (Q.ρ_τ a) = ρ₀_k a := by rw [Q.hρ_τ_eq]; rfl
    ext i; have hi := congrFun h1 i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Q.hmE_τ_def, Q.hmE_k_def, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hρ, hfst_comp] at hi ⊢
    exact hi
  have h_mat_red : Q.mD_k U.q₁₁ * Q.mE_k (star β - b₀) = Matrix.vecMulVec X₁₀ ξ₁₀ := by
    have h1 := congrArg (Matrix.map · fst_k) Q.hrank₁_τ
    have hρ : fst_k (Q.ρ_τ (β - b₀)) = 0 := by rw [Q.hρ_τ_eq]; exact hb_ρk
    have hmd : (Q.mD_τ U.q₁₁).map fst_k = Q.mD_k U.q₁₁ := by ext i j; simp [Q.hmD_τ_def, Q.hmD_k_def, hfst_comp]
    have hsub0 : (Q.mE_τ (star β - b₀) - Q.ρ_τ (β - b₀) • 1).map fst_k = Q.mE_k (star β - b₀) := by
      ext i j; by_cases hij : i = j
      · simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
          smul_eq_mul, mul_one, map_sub, Q.hmE_τ_def, Q.hmE_k_def, hfst_comp]
        rw [← map_sub fst_k, ← map_sub Q.ρ_τ, hρ, sub_zero]
      · simp [Q.hmE_τ_def, Q.hmE_k_def, hfst_comp, hij, smul_eq_mul]
    rw [Matrix.map_mul, hmd, hsub0] at h1
    exact h1.trans (by ext i j; simp [Matrix.vecMulVec, X₁₀, ξ₁₀])
  obtain ⟨hlie_k, hmD_k_act⟩ := carayol_isLieChart_pullback pkg.X P.hmE_lie P.hmD_act (x := x₀_base) P.hφ_k
  let V_k := x₀_base.toFamily.left ⁻¹ᵁ P.V_M
  let z_k : Fin (carayolAbelianDim F) → Γ(x₀_base.groupScheme.left, V_k) :=
    fun i ↦ x₀_base.toFamily.left.appLE P.V_M V_k (le_refl _) (P.z_M i)
  have hlie_k' : New.IsLieChart x₀_base.groupScheme (𝟙 (Spec (CommRingCat.of k))) V_k z_k Q.mE_k := by
    rw [show Q.mE_k = fun a ↦ (P.mE_M a).map P.φ_k.hom from funext Q.hmE_k_def]; exact hlie_k
  have hq_eq (q : 𝒪.carrier) :
      CarayolThetaObject.quatAct (X := pkg.X) x₀_base q = (Over.pullback x₀_base).map (pkg.X.quatAct q) := by
    have h1 := (carayol_pullback_quatAct_laws pkg.X x₀_base).2.2.2.2.2 (𝟙 x₀_base.groupScheme) q
    have h2 := x₀_base.pointEquiv_quatAct q (𝟙 x₀_base.groupScheme)
    erw [Category.id_comp] at h1 h2
    exact x₀_base.isGroupBaseChange.pointEquiv.injective (h2.trans h1.symm)
  have hmD_k_act' : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of k ⟶ C⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of k)⦄,
      Spec.map φ ≫ 𝟙 _ = t → ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
        ⦃v : Over.mk t ⟶ x₀_base.groupScheme⦄, New.IsInfinitesimal ψ v → ∀ q : 𝒪.carrier,
        New.tangentCoords z_k (v ≫ CarayolThetaObject.quatAct (X := pkg.X) x₀_base q) =
          (Q.mD_k q).map φ *ᵥ New.tangentCoords z_k v := by
    intro C φ t ht C' ψ _ v hv q
    rw [hq_eq q, Q.hmD_k_def]
    exact hmD_k_act ht hv q
  obtain ⟨L_base, hL_base⟩ := carayol_morita_exists_isLieLine hx_base hlie_k' hmD_k_act'
    hX₁₀_unit h_mat_red heig₁_k hmD_q11_X₁₀
  obtain ⟨e_y, _, he_y_inv_lin, he_y_quat⟩ := carayolLevelCover_gbcIso L y
  have he_y_inv_quat (q : 𝒪.carrier) :
      e_y.inv ≫ CarayolThetaObject.quatAct (X := L.toThetaFamily) y q =
        CarayolThetaObject.quatAct (X := pkg.X) x_base q ≫ e_y.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← he_y_quat, Category.assoc, e_y.hom_inv_id, Category.comp_id]
  let L_Y : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ y.groupScheme) :=
    { toFun := fun m ↦ L_base m ≫ e_y.inv
      map_zero' := by simp [AddMonObj.zero_comp]
      map_add' := fun m₁ m₂ ↦ by simp [AddMonObj.add_comp] }
  have hL_Y : CarayolMoritaIsLieLine (CarayolThetaObject.quatAct (X := L.toThetaFamily) y) U.q₁₁ ρ₀_k b₀ L_Y :=
    { apply_one_ne_zero := fun h0 ↦ hL_base.apply_one_ne_zero
        ((cancel_mono e_y.inv).mp (h0.trans (AddMonObj.zero_comp _).symm))
      fstHom_comp := fun m ↦ by
        change New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ (L_base m ≫ e_y.inv) = 0
        rw [← Category.assoc, hL_base.fstHom_comp m, AddMonObj.zero_comp]
      smul_apply := fun a m ↦ by
        change a • (L_base m ≫ e_y.inv) = L_base (ρ₀_k a * m) ≫ e_y.inv
        rw [← he_y_inv_lin.smul_comp, hL_base.smul_apply a m]
      quat_q11_apply := fun m ↦ by
        change (L_base m ≫ e_y.inv) ≫ _ = L_base m ≫ e_y.inv
        rw [Category.assoc, he_y_inv_quat U.q₁₁, ← Category.assoc, hL_base.quat_q11_apply m]
      scale_comp := fun m ↦ by
        change New.specOver.map _ ≫ (L_base 1 ≫ e_y.inv) = L_base m ≫ e_y.inv
        rw [← Category.assoc, hL_base.scale_comp m]
      exists_smul_quat_eq := fun v hv ↦ by
        obtain ⟨m, hm⟩ := hL_base.exists_smul_quat_eq (v ≫ e_y.hom)
          (by rw [← Category.assoc, hv, AddMonObj.zero_comp])
        refine ⟨m, ?_⟩
        change ((star β - (b₀ : 𝓞 E)) • v) ≫ CarayolThetaObject.quatAct (X := L.toThetaFamily) y U.q₁₁ =
          L_base m ≫ e_y.inv
        rw [← Category.comp_id v, ← e_y.hom_inv_id, ← Category.assoc,
          ← he_y_inv_lin.smul_comp, Category.assoc, he_y_inv_quat U.q₁₁, ← Category.assoc, hm] }
  refine ⟨⟨L_Y, hL_Y⟩, fun {B} _ _ _ m_frob e_u heu_ne u_J hu_pN hu_βN hu_eu hu_frob ↦ ?_⟩
  obtain ⟨e₀_gbc, he₀_lin, -, -⟩ := carayolLevelCover_gbcIso L x₀
  have _ : New.IsIsogeny (((p : 𝓞 E) ^ N) • 𝟙 x₀_base.groupScheme) :=
    carayol_isIsogeny_smul_id x₀_base (by simp [Fact.out (p := p.Prime) |>.ne_zero])
  have hρM_any (a : 𝓞 E) : P.φ_k.hom (P.ρ_M a) = ρ₀_k a := by
    have hc : (Spec.preimage (Spec.map P.φ_k ≫ P.s_M ≫ pkg.G.base.hom)).hom.comp (algebraMap (𝓞 E) _) = ρ₀_k := by
      rw [← Category.assoc, P.hφ_k, ← hx₀_base_ring, ← Category.assoc, New.specMap,
        Spec.preimage_comp, CommRingCat.hom_comp, Spec.preimage_map]; rfl
    rw [P.hρ_M_def]; simpa [Category.assoc] using RingHom.congr_fun hc a
  have hu_k : P.φ_k.hom P.u_M * ρ₀_k (star β - β) = 1 := by rw [← hρM_any (star β - β), ← map_mul, P.hu_M, map_one]
  let P_E_k' := P.P_E_M.map P.φ_k.hom
  have hsub : (P.mE_M (star β) - P.ρ_M β • 1).map P.φ_k.hom = Q.mE_k (star β) - ρ₀_k β • 1 := by
    ext i j; by_cases hij : i = j <;> simp [Q.hmE_k_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hρM_any β, hij]
  have hP_def : P_E_k' = P.φ_k.hom P.u_M • (Q.mE_k (star β) - ρ₀_k β • 1) := by
    dsimp only [P_E_k']; rw [P.hP_E_M_def, ← hsub]; ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; rfl
  have hP_idem : P_E_k' * P_E_k' = P_E_k' := by dsimp only [P_E_k']; rw [← Matrix.map_mul, P.hP_E_idem]
  have hP_eig' (a : 𝓞 E) : Q.mE_k a * P_E_k' = ρ₀_k a • P_E_k' := by
    have h1 := congrArg (fun M ↦ P.φ_k.hom P.u_M • M.map P.φ_k.hom) (P.hmE_im_eig_M a)
    have h2 : P.φ_k.hom P.u_M • (P.mE_M a * (P.mE_M (star β) - P.ρ_M β • 1)).map P.φ_k.hom = Q.mE_k a * P_E_k' := by
      rw [Matrix.map_mul, hsub, ← mul_smul_comm, ← hP_def, Q.hmE_k_def]
    have h3 : P.φ_k.hom P.u_M • (P.ρ_M a • (P.mE_M (star β) - P.ρ_M β • 1)).map P.φ_k.hom = ρ₀_k a • P_E_k' := by
      rw [show (P.ρ_M a • (P.mE_M (star β) - P.ρ_M β • 1)).map P.φ_k.hom = ρ₀_k a • (Q.mE_k (star β) - ρ₀_k β • 1) from by
        ext i j; simp [hρM_any a, ← hsub, smul_eq_mul], smul_comm, ← hP_def]
    exact h2.symm.trans (h1.trans h3)
  have hu_J_eq := carayol_morita_etale_away_from_u hlie_k'
    (fun a₁ a₂ ↦ by simp [Q.hmE_k_def, P.hmE_add, Matrix.map_add])
    (fun a₁ a₂ ↦ by simp only [Q.hmE_k_def]; rw [P.hmE_mul, Matrix.map_mul])
    (by simp [Q.hmE_k_def, P.hmE_one]) hb_ρk hu_k hP_def hP_idem hP_eig' hN heu_ne
    (u_J ≫ e₀_gbc.hom) (by rw [← he₀_lin.smul_comp, hu_pN, AddMonObj.zero_comp])
    (by rw [← he₀_lin.smul_comp, hu_βN, AddMonObj.zero_comp])
    (by rw [← he₀_lin.smul_comp, hu_eu, AddMonObj.zero_comp])
    (by rw [Over.comp_left, ← Category.assoc, hu_frob, Category.assoc, ← Over.comp_left, AddMonObj.zero_comp])
  exact (cancel_mono e₀_gbc.hom).mp (hu_J_eq.trans (AddMonObj.zero_comp _).symm)

end GbcAndLieLine

end Lib.HilbertGalois.Carayol
