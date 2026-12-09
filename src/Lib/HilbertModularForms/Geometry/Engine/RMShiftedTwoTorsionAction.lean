module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedOpenFamily
import Lib.HilbertModularForms.Geometry.Engine.EquivRelOrbitCover
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Lib.HilbertModularForms.Geometry.Engine.RMConnectedAbelian
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemannAux
import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlatAux
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! Free `A_{U♯}[2]`-equivalence relation and stable affine cover on `U♯`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

/-- The commutative group-object structure on `Xsh.A_U`. -/
@[instance_reducible]
def rmShiftedAbelianGrpObj (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    GrpObj Xsh.A_U where
  one := AddMonObj.zero (X := Xsh.A_U)
  mul := AddMonObj.add (X := Xsh.A_U)
  inv := AddGrpObj.neg (X := Xsh.A_U)
  one_mul := AddMonObj.zero_add (X := Xsh.A_U)
  mul_one := AddMonObj.add_zero (X := Xsh.A_U)
  mul_assoc := AddMonObj.add_assoc (X := Xsh.A_U)
  left_inv := AddGrpObj.left_neg (X := Xsh.A_U)
  right_inv := AddGrpObj.right_neg (X := Xsh.A_U)

/-- `Xsh.A_U` as a `TauCeti.AlgebraicGeometry.AbelianScheme` over `Xsh.U_sh.toScheme`. -/
def rmShiftedAbelianScheme (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    AbelianScheme Xsh.U_sh.toScheme where
  toOver := Xsh.A_U
  grpObj := rmShiftedAbelianGrpObj Xsh
  isProper := Xsh.embeds.isProper
  smooth := Xsh.isAbelian.toSmooth
  geometricallyConnected := geometricallyConnected_of_isAbelianScheme

instance rmShiftedAbelianScheme_isCommMonObj (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    IsCommMonObj (rmShiftedAbelianScheme Xsh).toOver where
  mul_comm := IsCommAddMonObj.add_comm (X := Xsh.A_U)

/-- Multiplication by `m : ℕ` on `rmShiftedAbelianScheme Xsh`. -/
def rmShiftedNSMulHom (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (m : ℕ) :
    rmShiftedAbelianScheme Xsh ⟶ rmShiftedAbelianScheme Xsh :=
  AbelianScheme.homMk ((m : 𝓞 F) • 𝟙 Xsh.A_U) (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U))
    (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U))

private lemma rmShiftedNSMulHom_toOverHom (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (m : ℕ) :
    (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) : Xsh.A_U ⟶ Xsh.A_U) = m • 𝟙 Xsh.A_U :=
  (AbelianScheme.toOverHom_homMk (A := rmShiftedAbelianScheme Xsh) (B := rmShiftedAbelianScheme Xsh) ((m : 𝓞 F) • 𝟙 Xsh.A_U)
    (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U)) (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U))).trans (Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 Xsh.A_U))

theorem rmShiftedNSMulHom_isIsogeny (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {m : ℕ} (hm : m ≠ 0) : AbelianScheme.IsIsogeny (rmShiftedNSMulHom Xsh m) := by
  rw [AbelianScheme.isIsogeny_iff_isFinite_and_surjective]
  have h_fin : IsFinite (m • 𝟙 Xsh.A_U).left := by
    have : IsProper Xsh.A_U.hom := Xsh.embeds.isProper; have : IsProper ((m • 𝟙 Xsh.A_U).left ≫ Xsh.A_U.hom) := by rw [Over.w]; exact Xsh.embeds.isProper
    refine (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨IsProper.of_comp _ Xsh.A_U.hom, LocallyQuasiFinite.of_fiberToSpecResidueField _ fun y ↦ ?_⟩
    let t₁ := Xsh.A_U.left.fromSpecResidueField y; let t := t₁ ≫ Xsh.A_U.hom; have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t; let fib := (Over.pullback t).obj Xsh.A_U
    have h_par : (Xsh.N_U.pull ((Over.mapPullbackAdj t).counit.app Xsh.A_U).left).picClass.ParallelogramLaw (A := fib) := by
      simp [Pic.ParallelogramLaw, ↓h_gbc.atPoint_picClass_pull, Xsh.parallelogram _]
    have h_quasi := locallyQuasiFinite_of_pull_picClass (Xsh.embeds.of_isPullback h_gbc.isPullback) (pow_ne_zero 2 hm) (pull_nsmul_eq_sq_smul h_par m)
    have : IsProper (m • 𝟙 fib).left := have : IsProper fib.hom := (Xsh.embeds.of_isPullback h_gbc.isPullback).isProper; have : IsProper ((m • 𝟙 fib).left ≫ fib.hom) := (by simpa only [Over.w] using this); IsProper.of_comp _ fib.hom
    have : IsFinite (m • 𝟙 fib).left := (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨this, h_quasi⟩
    have h_pb1 := IsPullback.of_bot (by rw [Over.w, Over.w]; exact h_gbc.isPullback) (h_gbc.nsmul_id_comp m).symm h_gbc.isPullback
    let u : Spec (Xsh.A_U.left.residueField y) ⟶ fib.left := pullback.lift t₁ (𝟙 _) rfl; have h_pb2 := IsPullback.of_hasPullback (m • 𝟙 fib).left u
    have h_pb := (pullback.lift_fst t₁ (𝟙 _) rfl : u ≫ ((Over.mapPullbackAdj t).counit.app Xsh.A_U).left = t₁) ▸ (h_pb2.flip.paste_vert h_pb1.flip).flip
    have : IsFinite (pullback.snd (m • 𝟙 fib).left u) := MorphismProperty.of_isPullback h_pb2 inferInstance
    have : IsFinite ((m • 𝟙 Xsh.A_U).left.fiberToSpecResidueField y) := by
      change IsFinite (pullback.snd (m • 𝟙 Xsh.A_U).left t₁); rw [(Iso.eq_inv_comp h_pb.isoPullback).mpr h_pb.isoPullback_hom_snd]
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact inferInstance
  have h_eq : (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) : Xsh.A_U ⟶ Xsh.A_U).left = (m • 𝟙 Xsh.A_U).left := congrArg Over.Hom.left (rmShiftedNSMulHom_toOverHom Xsh m)
  exact ⟨h_eq ▸ h_fin, h_eq ▸ Xsh.isAbelian.nsmul_surjective m hm⟩

/-- The finite locally free 2-torsion group scheme `A_{U♯}[2]` over `U♯`. -/
def rmShiftedTwoTorsion (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    FiniteFlatCommGroupScheme Xsh.U_sh.toScheme :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    rmShiftedAbelianScheme_isCommMonObj Xsh
  letI : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  letI : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  letI : LocallyOfFinitePresentation
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  FiniteFlatCommGroupScheme.ofKernel (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2))

/-- Canonical inclusion `A_{U♯}[2] ↪ A_{U♯}` over `U♯`. -/
def rmShiftedTwoTorsionι (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmShiftedTwoTorsion Xsh).toOver ⟶ Xsh.A_U :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    rmShiftedAbelianScheme_isCommMonObj Xsh
  letI : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  letI : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  letI : LocallyOfFinitePresentation
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2))).hom.hom

private lemma rmShiftedTwoTorsionι_aux (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Mono (rmShiftedTwoTorsionι Xsh) ∧ (2 : ℕ) • rmShiftedTwoTorsionι Xsh = 0 ∧ (MonObj.one (X := (rmShiftedTwoTorsion Xsh).toOver) ≫ rmShiftedTwoTorsionι Xsh = 0) ∧
      ∀ {Y : Over Xsh.U_sh.toScheme} (w : Y ⟶ Xsh.A_U), (2 : ℕ) • w = 0 → ∃ u : Y ⟶ (rmShiftedTwoTorsion Xsh).toOver, u ≫ rmShiftedTwoTorsionι Xsh = w := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X := rmShiftedAbelianScheme_isCommMonObj Xsh
  let : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left := (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  let : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left := (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  let : LocallyOfFinitePresentation (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left := AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  let f := AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)
  have : Mono (FiniteFlatCommGroupScheme.ofKernelι f) := Limits.mono_of_isLimit_fork (FiniteFlatCommGroupScheme.isLimitOfKernelι _)
  refine ⟨(Grp.forget (Over Xsh.U_sh.toScheme)).map_mono _, ?_, IsMonHom.one_hom (FiniteFlatCommGroupScheme.ofKernelι f).hom.hom, fun {Y} w hw ↦ ?_⟩
  · have h := congrArg (fun g ↦ g.hom.hom) (FiniteFlatCommGroupScheme.ofKernelι_comp f); rw [Grp.comp_hom_hom] at h; change _ = toUnit _ ≫ (AddMonObj.zero : 𝟙_ _ ⟶ Xsh.A_U) at h
    have h_lhs : (FiniteFlatCommGroupScheme.ofKernelι f).hom.hom ≫ f.hom.hom = (2 : ℕ) • rmShiftedTwoTorsionι Xsh := by
      change rmShiftedTwoTorsionι Xsh ≫ f.hom.hom = _; rw [AbelianScheme.toGrpFunctor_map_hom_hom]
      exact (congrArg (fun k : Xsh.A_U ⟶ Xsh.A_U ↦ rmShiftedTwoTorsionι Xsh ≫ k) (rmShiftedNSMulHom_toOverHom Xsh 2)).trans (by rw [comp_nsmul, Category.comp_id])
    exact h_lhs.symm.trans (h.trans (AddMonObj.comp_zero _))
  · let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso (limit.isLimit (parallelPair f 0))
    let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X := Over.homMk w.left w.w
    have hw' : w' ≫ f.hom.hom = toUnit Y ≫ MonObj.one := Over.OverMorphism.ext <| by
      rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom, congrArg Over.Hom.left (rmShiftedNSMulHom_toOverHom Xsh 2)]
      exact congrArg Over.Hom.left (show w ≫ (2 • 𝟙 Xsh.A_U) = toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ Xsh.A_U) by rw [comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm)
    exact ⟨TauCeti.GroupScheme.kernelLift (f := f) w' hw' ≫ e_ker.inv.hom.hom, (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (congrArg (fun g ↦ g.hom.hom) ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp (limit.isLimit (parallelPair f 0)) .zero))).trans
        ((TauCeti.GroupScheme.kernelLift_ι w' hw').trans (Over.OverMorphism.ext rfl))⟩

private lemma rmShiftedTwoTorsion_baseChange_etale (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
    Etale (Limits.pullback.snd (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU p)) := by
  let Gℂ := (Over.pullback (Xsh.ηU p)).obj (rmShiftedTwoTorsion Xsh).toOver; have hpb := IsPullback.of_hasPullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU p)
  have : Flat Gℂ.hom := MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).flat; have : LocallyOfFinitePresentation Gℂ.hom := MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have : FormallyUnramified Gℂ.hom := FormallyUnramified.of_hom_ext Gℂ.hom fun R S φ hφ_s hφ_sq g₁ g₂ h_red h_b ↦ by
    let t := g₁ ≫ Gℂ.hom; let ιℂ := (Over.pullback (Xsh.ηU p)).map (rmShiftedTwoTorsionι Xsh); have := (rmShiftedTwoTorsionι_aux Xsh).1; have : Mono ιℂ := (Over.pullback _).map_mono _
    let y : Over.mk t ⟶ (Over.pullback (Xsh.ηU p)).obj Xsh.A_U := Over.homMk g₁ rfl ≫ ιℂ - Over.homMk g₂ h_b.symm ≫ ιℂ; have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
    have h_nat : (Over.map (Xsh.ηU p)).map ιℂ ≫ ((Over.mapPullbackAdj (Xsh.ηU p)).counit.app Xsh.A_U) = ((Over.mapPullbackAdj (Xsh.ηU p)).counit.app (rmShiftedTwoTorsion Xsh).toOver) ≫ rmShiftedTwoTorsionι Xsh := (Over.mapPullbackAdj (Xsh.ηU p)).counit.naturality _
    have h_two (x : Over.mk t ⟶ Gℂ) : (2 : ℕ) • (x ≫ ιℂ) = 0 := h_gbc.pointEquiv.injective <| by
      rw [map_nsmul, map_zero, h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc, h_nat, ← Category.assoc, ← comp_nsmul, (rmShiftedTwoTorsionι_aux Xsh).2.1, AddMonObj.comp_zero]
    have : New.IsSqZeroExt φ := ⟨hφ_s, fun {a b} ha hb ↦ by have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := (by rw [sq]; exact Ideal.mul_mem_mul ha hb); rwa [hφ_sq] at hab⟩
    have hy_inf : New.IsInfinitesimal φ y := by rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]; exact Over.OverMorphism.ext (by simp [reassoc_of% h_red])
    have h2u : IsUnit ((2 : ℕ) : R) := by simpa only [map_natCast] using (by norm_num : IsUnit ((2 : ℕ) : ℂ)).map (Scheme.Spec.preimage t).unop.hom
    have h_sm := (smoothOfRelativeDimension_isStableUnderBaseChange (Module.finrank ℚ F)).of_isPullback h_gbc.isPullback Xsh.relDim
    exact congrArg CommaMorphism.left ((cancel_mono ιℂ).1 (sub_eq_zero.mp ((hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero h_sm (toUnit _) 2).1 h2u (by dsimp [y]; rw [smul_sub, h_two, h_two, sub_self]))))
  exact Etale.of_formallyUnramified_of_flat Gℂ.hom

private lemma rmShiftedTwoTorsion_finrank (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (t : Xsh.U_sh.toScheme) :
    (rmShiftedTwoTorsion Xsh).structureMap.finrank t = 2 ^ (2 * Module.finrank ℚ F) := by
  obtain ⟨δ, h_dense⟩ := Xsh.τ₀_dense.exists_mem_open ((rmShiftedTwoTorsion Xsh).structureMap.isLocallyConstant_finrank.isOpen_fiber _) ⟨t, rfl⟩
  let p := (Xsh.τ₀, δ); let Gℂ := (Over.pullback (Xsh.ηU p)).obj (rmShiftedTwoTorsion Xsh).toOver
  have := (rmShiftedTwoTorsion Xsh).finite; have := (rmShiftedTwoTorsion Xsh).flat
  have : IsFinite Gℂ.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU p)) inferInstance; have : Etale Gℂ.hom := rmShiftedTwoTorsion_baseChange_etale Xsh p
  have h_pb_fin : (rmShiftedTwoTorsion Xsh).structureMap.finrank (Xsh.ηU p (IsLocalRing.closedPoint ℂ)) = Gℂ.hom.finrank (IsLocalRing.closedPoint ℂ) := (Scheme.Hom.finrank_pullback_snd _ (Xsh.ηU p) _).symm
  have h_fr : (rmShiftedTwoTorsion Xsh).structureMap.finrank t = Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) := by
    rw [← show (rmShiftedTwoTorsion Xsh).structureMap.finrank (Xsh.ηU p (IsLocalRing.closedPoint ℂ)) = _ from h_dense, h_pb_fin]; exact (natCard_eq_finrank_of_isFinite_of_etale_complex Gℂ.hom).symm
  let ιℂ := (Over.pullback (Xsh.ηU p)).map (rmShiftedTwoTorsionι Xsh); have := (rmShiftedTwoTorsionι_aux Xsh).1; have : Mono ιℂ := (Over.pullback _).map_mono _
  let h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
  have h_nat : (Over.map (Xsh.ηU p)).map ιℂ ≫ ((Over.mapPullbackAdj (Xsh.ηU p)).counit.app Xsh.A_U) = ((Over.mapPullbackAdj (Xsh.ηU p)).counit.app (rmShiftedTwoTorsion Xsh).toOver) ≫ rmShiftedTwoTorsionι Xsh := (Over.mapPullbackAdj (Xsh.ηU p)).counit.naturality _
  have h_aux (g : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) : h_gbc.pointEquiv (g ≫ ιℂ) = ((Over.mapPullbackAdj (Xsh.ηU p)).homEquiv _ _).symm g ≫ rmShiftedTwoTorsionι Xsh := by
    rw [h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc, h_nat, ← Category.assoc]; erw [← (Over.mapPullbackAdj (Xsh.ηU p)).homEquiv_symm_apply]; rfl
  let inv_pt (w : {w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (Xsh.ηU p)).obj Xsh.A_U // (2 : ℕ) • w = 0}) :=
    ((Over.mapPullbackAdj (Xsh.ηU p)).homEquiv _ _) (Classical.choose ((rmShiftedTwoTorsionι_aux Xsh).2.2.2 (h_gbc.pointEquiv w.1) (by rw [← map_nsmul, w.2, map_zero])))
  have h_inv_pt (w : _) : inv_pt w ≫ ιℂ = w.1 := by
    apply h_gbc.pointEquiv.injective; rw [h_aux]; dsimp only [inv_pt]; erw [Equiv.symm_apply_apply]; exact Classical.choose_spec ((rmShiftedTwoTorsionι_aux Xsh).2.2.2 (h_gbc.pointEquiv w.1) (by rw [← map_nsmul, w.2, map_zero]))
  let eqv : (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) ≃ {w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (Xsh.ηU p)).obj Xsh.A_U // (2 : ℕ) • w = 0} :=
    { toFun := fun z ↦ ⟨z ≫ ιℂ, h_gbc.pointEquiv.injective <| by rw [map_nsmul, map_zero, h_aux, ← comp_nsmul, (rmShiftedTwoTorsionι_aux Xsh).2.1, AddMonObj.comp_zero]⟩,
      invFun := inv_pt, left_inv := fun z ↦ (cancel_mono ιℂ).1 (h_inv_pt _), right_inv := fun w ↦ Subtype.ext (h_inv_pt w) }
  have h_dim : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    simp only [RMComplexSpace, Module.finrank_pi]; rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  rw [h_fr, Nat.card_congr eqv, (Xsh.u p).card_torsion two_ne_zero, h_dim, mul_comm]

private lemma isReduced_of_flat_of_isDense_finite {X S : Scheme.{0}} (f : X ⟶ S) [Flat f] [IsReduced S]
    {Z : Type} [Finite Z] {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)} (hη_dense : IsDenseFamily η) (h_fib : ∀ z : Z, IsReduced (pullback f (η z))) : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ (f x)); obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxU)
    let Z_U := {z : Z // LandsIn (η z) U}; let := Fintype.ofFinite Z_U
    classical
    let ψz (z : Z_U) := New.PointFn.evalSection (η z.1) z.2; let ψ : Γ(S, U) ⟶ .of (Z_U → ℂ) := CommRingCat.ofHom (RingHom.pi fun z ↦ (ψz z).hom)
    have hψ_inj : Function.Injective ψ.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_ext := New.IsSeparatingFamily.pointFn_ext ⟨inferInstance, hη_dense⟩ (New.PointFn.isRegularOn_ofSection a) (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
        (fun z hz ↦ by rw [New.PointFn.ofSection_eq hz, New.PointFn.ofSection_eq hz, map_zero]; exact congrFun ha ⟨z, hz⟩) Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec, New.PointFn.ofSection_map_fromSpec] at h_ext
    let A : Type := Γ(S, U); let B : Type := Γ(X, W); algebraize [(f.appLE U W hWU).hom, ψ.hom]; have : Module.Flat A B := HasRingHomProperty.appLE @Flat f inferInstance ⟨U, hU⟩ ⟨W, hW⟩ hWU
    have h_inc_inj : Function.Injective (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := Z_U → ℂ)).toRingHom := fun b₁ b₂ hb ↦
      (Module.Flat.lTensor_preserves_injective_linearMap (M := B) (Algebra.linearMap A (Z_U → ℂ)) hψ_inj).comp (TensorProduct.rid A B).symm.injective (by simpa [Algebra.linearMap_apply] using hb)
    have h_red_z (z : Z_U) : _root_.IsReduced (letI := (ψz z).hom.toAlgebra; TensorProduct A B ℂ) := by
      let := (ψz z).hom.toAlgebra; have hψ_comp := New.PointFn.map_evalSection_fromSpec hU z.2; let P0 := pullback (Spec.map (f.appLE U W hWU)) (Spec.map (ψz z))
      let g : P0 ⟶ pullback f (η z.1) := pullback.lift (pullback.fst _ _ ≫ hW.fromSpec) (pullback.snd _ _) (by rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc, pullback.condition, Category.assoc, hψ_comp])
      have hg_pb : IsPullback g (pullback.fst _ _) (pullback.fst f (η z.1)) hW.fromSpec := ⟨⟨by simp [g]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd f (η z.1))
        ((cancel_mono hU.fromSpec).1 (by rw [Category.assoc, Category.assoc, hψ_comp, hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc, ← s.condition, Category.assoc, pullback.condition, Category.assoc])))
        (fun s ↦ by apply pullback.hom_ext <;> simp [g, s.condition]) (fun _ ↦ by simp) (fun s m hm₁ hm₂ ↦ by apply pullback.hom_ext; { simpa [g] using hm₂ }; { rw [pullback.lift_snd, ← hm₁, Category.assoc]; simp [g] })⟩⟩
      have := h_fib z.1; have : IsOpenImmersion g := MorphismProperty.of_isPullback hg_pb.flip inferInstance; have : IsReduced P0 := isReduced_of_isOpenImmersion g
      have : IsReduced (Spec (.of (TensorProduct A B ℂ))) := isReduced_of_isOpenImmersion (pullbackSpecIso A B ℂ).inv; exact isReduced_of_injective (Scheme.ΓSpecIso (.of (TensorProduct A B ℂ))).inv.hom (ConcreteCategory.bijective_of_isIso _).1
    let modPi : Module A (Z_U → ℂ) := Algebra.toModule
    have : _root_.IsReduced B := ⟨fun b ⟨k, hk⟩ ↦ h_inc_inj <| by
      rw [map_zero]; change b ⊗ₜ[A] (1 : Z_U → ℂ) = 0; let e (z : Z_U) : Z_U → ℂ := fun w ↦ if w = z then 1 else 0; rw [show (1 : Z_U → ℂ) = ∑ z : Z_U, e z from by ext w; simp [e], TensorProduct.tmul_sum]
      refine Finset.sum_eq_zero fun z _ ↦ ?_; let := (ψz z).hom.toAlgebra; let := modPi
      let ιz : ℂ →ₗ[A] (Z_U → ℂ) := ⟨⟨fun c w ↦ if w = z then c else 0, fun _ _ ↦ by ext w; by_cases h : w = z <;> simp [h]⟩, fun a c ↦ by ext w; by_cases h : w = z <;> simp [h, Algebra.smul_def]; left; rfl⟩
      have h_z0 : (b ⊗ₜ[A] (1 : ℂ) : TensorProduct A B ℂ) = 0 := (h_red_z z).eq_zero _ ⟨k, by rw [← Algebra.TensorProduct.includeLeft_apply (S := A) b, ← map_pow, hk, map_zero]⟩
      rw [show e z = ιz 1 from by ext w; simp [e, ιz]]; exact (congrArg (LinearMap.lTensor B ιz) h_z0).trans (map_zero _)⟩
    have : IsReduced (Spec (.of B)) := inferInstance; obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW
    exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
  exact isReduced_of_isReduced_stalk X

section TranslateHelpers
variable [Fintype (RMLevelIndex P e (r * r * n))]

private noncomputable def rmShiftedEmbedToProj (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Over.mk (Xsh.A_U.hom ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom) ⟶ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  let h := Xsh.embeds.isLinearSystem.exists_hom_projSpace (Xsh.A_U.hom ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom); Over.homMk h.choose h.choose_spec.1

private noncomputable def rmShiftedTranslateCoord (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    Over.mk ((rmShiftedTwoTorsion Xsh).structureMap ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom) ⟶ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  Over.homMk ((toUnit (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left ≫ (rmShiftedEmbedToProj Xsh).left) (by rw [Category.assoc, Over.w]; dsimp; rw [Over.w_assoc]; rfl)

private noncomputable def rmShiftedTranslateLevel (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Over.mk ((rmShiftedTwoTorsion Xsh).structureMap ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom) ⟶
      ∏ᶜ fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  Pi.lift (rmShiftedTranslateCoord Xsh)

private lemma rmShiftedEmbedToProj_pull (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    ((hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).pull (rmShiftedEmbedToProj Xsh).left = Xsh.N_U :=
  (Xsh.embeds.isLinearSystem.exists_hom_projSpace (Xsh.A_U.hom ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)).choose_spec.2

private lemma mono_lift_rmShiftedTranslateLevel (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Mono (prod.lift (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedTranslateLevel Xsh).left) := by
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  have ha_base : a ≫ (rmShiftedTwoTorsion Xsh).structureMap = b ≫ (rmShiftedTwoTorsion Xsh).structureMap := by simpa using hab =≫ prod.fst
  have ha_lvl : a ≫ (rmShiftedTranslateLevel Xsh).left = b ≫ (rmShiftedTranslateLevel Xsh).left := by simpa using hab =≫ prod.snd
  have hπ : (rmShiftedTranslateLevel Xsh).left ≫ (Pi.π (fun _ ↦ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))) 0).left = (rmShiftedTranslateCoord Xsh 0).left := by
    rw [← Over.comp_left]; exact congrArg Over.Hom.left (by simp [rmShiftedTranslateLevel])
  have ha0 : a ≫ (rmShiftedTranslateCoord Xsh 0).left = b ≫ (rmShiftedTranslateCoord Xsh 0).left := by rw [← hπ, ← Category.assoc, ha_lvl, Category.assoc]
  have hσ0 : Xsh.σ 0 = 0 := (AddMonoidHom.mk' Xsh.σ Xsh.σ_add).map_zero
  have hshift0 : (rmShiftedTranslateCoord Xsh 0).left = (rmShiftedTwoTorsionι Xsh).left ≫ (rmShiftedEmbedToProj Xsh).left := by
    change (toUnit _ ≫ Xsh.σ 0 + rmShiftedTwoTorsionι Xsh).left ≫ _ = _; rw [hσ0, AddMonObj.comp_zero, zero_add]
  have ha0' : (a ≫ (rmShiftedTwoTorsionι Xsh).left) ≫ (rmShiftedEmbedToProj Xsh).left = (b ≫ (rmShiftedTwoTorsionι Xsh).left) ≫ (rmShiftedEmbedToProj Xsh).left := by simpa only [hshift0, Category.assoc] using ha0
  have h_pull : Xsh.N_U.pull (a ≫ (rmShiftedTwoTorsionι Xsh).left) = Xsh.N_U.pull (b ≫ (rmShiftedTwoTorsionι Xsh).left) := by rw [← rmShiftedEmbedToProj_pull Xsh, ← LineBundle.pull_comp, ha0', LineBundle.pull_comp]
  have h_ι := Xsh.embeds.ext h_pull (by rw [Category.assoc, Category.assoc, Over.w]; exact ha_base); have := (rmShiftedTwoTorsionι_aux Xsh).1
  exact congrArg Over.Hom.left ((cancel_mono (rmShiftedTwoTorsionι Xsh)).1 (OverMorphism.ext h_ι : (Over.homMk a rfl : Over.mk _ ⟶ _) ≫ rmShiftedTwoTorsionι Xsh = (Over.homMk b ha_base.symm : Over.mk _ ⟶ _) ≫ rmShiftedTwoTorsionι Xsh))

private lemma rmShiftedTranslateCoord_isHomogeneousCoords (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (p : HilbertHalfSpace F × RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
    (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU p) {v : RMComplexSpace F}
    (hv : (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv ((Xsh.u p).expMap v) = Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy)) :
    ((hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords (y ≫ (rmShiftedTranslateCoord Xsh ω).left)
      (fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω + v)) := by
  let shiftω := toUnit (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω + rmShiftedTwoTorsionι Xsh
  rw [show y ≫ (rmShiftedTranslateCoord Xsh ω).left = (y ≫ shiftω.left) ≫ (rmShiftedEmbedToProj Xsh).left from (Category.assoc _ _ _).symm, ← IsHomogeneousCoords.pull_iff, rmShiftedEmbedToProj_pull Xsh]
  let y_over : (Over.map (Xsh.ηU p)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ (rmShiftedTwoTorsion Xsh).toOver := Over.homMk y (by simp [hy]); let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
  have h_pt : y_over ≫ shiftω = hbc.pointEquiv ((Xsh.u p).expMap (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω + v)) := by
    have h_yι : y_over ≫ rmShiftedTwoTorsionι Xsh = Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) := OverMorphism.ext rfl
    have h_σ : toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ Xsh.σ ω = hbc.pointEquiv ((Xsh.u p).expMap (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω)) := by rw [← Xsh.σ_at ω p]; exact OverMorphism.ext (by simp)
    rw [comp_add, ← Category.assoc, Subsingleton.elim (y_over ≫ toUnit _) (toUnit _), h_yι, h_σ, ← hv, ← map_add, ← map_add]
  rw [show y ≫ shiftω.left = (hbc.pointEquiv ((Xsh.u p).expMap (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω + v))).left from by rw [← h_pt]; rfl]
  have h_th := (Xsh.u_theta p).hasFieldCoords (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω + v); rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h_th; rwa [IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
end TranslateHelpers

private lemma rmShiftedTwoTorsion_isEquivalenceRelation [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p₂ : (rmShiftedTwoTorsion Xsh).carrier ⟶ Xsh.U_sh.toScheme) [IsReduced (rmShiftedTwoTorsion Xsh).carrier]
    (hp₂_over : p₂ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = (rmShiftedTwoTorsion Xsh).structureMap ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)
    (h_rc : ∀ {Z : Scheme} (a b : Z ⟶ (rmShiftedTwoTorsion Xsh).carrier), a ≫ (rmShiftedTwoTorsion Xsh).structureMap = b ≫ (rmShiftedTwoTorsion Xsh).structureMap → a ≫ p₂ = b ≫ p₂ → a = b)
    (h_fib_red : ∀ p : HilbertHalfSpace F × RMTwoTorsionIndex P, IsReduced (pullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU p)))
    {ptR : (HilbertHalfSpace F × RMTwoTorsionIndex P) → RMTwoTorsionIndex P → (Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)}
    (hptR_base : ∀ p δ, ptR p δ ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU p) (hptR_p₂ : ∀ p δ, ptR p δ ≫ p₂ = Xsh.ηU (p.1, p.2 + δ))
    (hptR_dense : IsDenseFamily (fun q : RMTwoTorsionIndex P × RMTwoTorsionIndex P ↦ ptR (Xsh.τ₀, q.1) q.2)) (h_surj_pt : ∀ p y, y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU p → ∃ δ, y = ptR p δ)
    (h0_p₂ : ∀ δ, (Xsh.ηU (Xsh.τ₀, δ) ≫ (MonObj.one (X := (rmShiftedTwoTorsion Xsh).toOver)).left) ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ)) : IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap p₂ := by
  let R := (rmShiftedTwoTorsion Xsh).carrier; let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  have := (rmShiftedTwoTorsion Xsh).finite; have := (rmShiftedTwoTorsion Xsh).flat; have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation; have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  let U₀ : Over (Spec (.of O)) := Over.mk (Xsh.U_sh.ι ≫ Csh.scheme.hom); have : IsReduced Xsh.U_sh.toScheme := isReduced_of_isOpenImmersion Xsh.U_sh.ι; have : IsReduced U₀.left := ‹IsReduced Xsh.U_sh.toScheme›
  have h_sep_U : IsSeparated U₀.hom := have : IsProper Csh.scheme.hom := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).1; MorphismProperty.comp_mem @IsSeparated Xsh.U_sh.ι Csh.scheme.hom inferInstance inferInstance
  have h_pb_prod : IsPullback (fst U₀ U₀).left (snd U₀ U₀).left U₀.hom U₀.hom := IsPullback.of_isLimit' ⟨pullback.condition⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ (CartesianMonoidalCategory.lift (Over.homMk c.fst (by simpa using c.condition) : Over.mk (c.snd ≫ U₀.hom) ⟶ U₀) (Over.homMk c.snd rfl : Over.mk (c.snd ≫ U₀.hom) ⟶ U₀)).left) (fun _ ↦ by simp) (fun _ ↦ by simp) fun c m hm₁ hm₂ ↦
    congrArg CommaMorphism.left (show (Over.homMk m (by rw [← Over.w (snd U₀ U₀), ← Category.assoc, hm₂]; rfl) : Over.mk (c.snd ≫ U₀.hom) ⟶ U₀ ⊗ U₀) = CartesianMonoidalCategory.lift (Over.homMk c.fst (by simpa using c.condition)) (Over.homMk c.snd rfl) by
      ext1 <;> apply Over.OverMorphism.ext; { simpa [Over.fst_left] using hm₁ }; { simpa [Over.snd_left] using hm₂ })
  have h_sep_fst : IsSeparated (fst U₀ U₀).left := MorphismProperty.of_isPullback h_pb_prod.flip h_sep_U
  let R₀ : Over (Spec (.of O)) := Over.mk (p₁ ≫ U₀.hom); let j_R : R₀ ⟶ U₀ ⊗ U₀ := CartesianMonoidalCategory.lift (Over.homMk p₁ rfl) (Over.homMk p₂ (by change p₂ ≫ U₀.hom = p₁ ≫ U₀.hom; exact hp₂_over))
  have h_mono_jR : Mono j_R.left := ⟨fun a b hab ↦ h_rc a b (by simpa [j_R] using hab =≫ (fst U₀ U₀).left) (by simpa [j_R] using hab =≫ (snd U₀ U₀).left)⟩
  have h_prop_jR : IsProper j_R.left := have : IsProper (j_R.left ≫ (fst U₀ U₀).left) := (by simpa [j_R] using (inferInstance : IsProper p₁)); IsProper.of_comp j_R.left (fst U₀ U₀).left
  have : IsClosedImmersion j_R.left := (IsClosedImmersion.iff_isProper_and_mono j_R.left).2 ⟨h_prop_jR, h_mono_jR⟩
  let r_mor : Xsh.U_sh.toScheme ⟶ R := (MonObj.one (X := (rmShiftedTwoTorsion Xsh).toOver)).left; have hr1 : r_mor ≫ p₁ = 𝟙 _ := Over.w _
  have hr2 : r_mor ≫ p₂ = 𝟙 _ := congrArg Over.Hom.left (New.IsSeparatingFamily.hom_ext (η := fun δ ↦ Xsh.ηU (Xsh.τ₀, δ) ≫ U₀.hom) ⟨inferInstance, Xsh.τ₀_dense⟩
    (X := U₀) (G := U₀) (e := fun δ ↦ Over.homMk (Xsh.ηU (Xsh.τ₀, δ)) rfl) (f := Over.homMk (r_mor ≫ p₂) (by change r_mor ≫ p₂ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = _; rw [hp₂_over, ← Category.assoc, hr1, Category.id_comp]; rfl))
    (g := 𝟙 U₀) fun δ ↦ Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans ((h0_p₂ δ).trans (Category.comp_id _).symm)))
  let j_swap : R₀ ⟶ U₀ ⊗ U₀ := CartesianMonoidalCategory.lift (Over.homMk p₂ (by change p₂ ≫ U₀.hom = p₁ ≫ U₀.hom; exact hp₂_over)) (Over.homMk p₁ rfl)
  let mkR {p} (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU p) : Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ R₀ :=
    Over.homMk y (by change y ≫ p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = _; rw [← Category.assoc, hy, ← Category.assoc, Xsh.ηU_eq]; exact (Csh.point _).w)
  let : IsReduced R₀.left := ‹IsReduced R›
  obtain ⟨s_mor, hs_fac⟩ := New.exists_lift_of_dense_preimage j_R.left j_swap.left <| hptR_dense.mono (Set.range_subset_iff.2 fun q ↦ ⟨ptR (Xsh.τ₀, q.1 + q.2) (-q.2) (IsLocalRing.closedPoint ℂ),
    congrArg (fun f ↦ f (IsLocalRing.closedPoint ℂ)) <| congrArg Over.Hom.left <| show mkR (ptR (Xsh.τ₀, q.1 + q.2) (-q.2)) (hptR_base _ _) ≫ j_R = mkR (ptR (Xsh.τ₀, q.1) q.2) (hptR_base _ _) ≫ j_swap by
      ext1; { rw [Category.assoc, Category.assoc, lift_fst, lift_fst]; apply Over.OverMorphism.ext; simp [mkR]; rw [hptR_base, hptR_p₂] }
      { rw [Category.assoc, Category.assoc, lift_snd, lift_snd]; apply Over.OverMorphism.ext; simp [mkR]; rw [hptR_p₂, hptR_base, add_neg_cancel_right] }⟩)
  let Q := pullback p₂ p₁; have hpb_p := IsPullback.of_hasPullback p₂ p₁; have : Flat (pullback.fst p₂ p₁) := MorphismProperty.of_isPullback hpb_p.flip ‹_›; have : LocallyOfFinitePresentation (pullback.fst p₂ p₁) := MorphismProperty.of_isPullback hpb_p.flip ‹_›
  have : IsReduced Q := isReduced_of_flat_of_isDense_finite (pullback.fst p₂ p₁) hptR_dense fun q ↦ have : IsReduced (pullback p₁ (ptR (Xsh.τ₀, q.1) q.2 ≫ p₂)) := (hptR_p₂ _ _) ▸ h_fib_red (Xsh.τ₀, q.1 + q.2); isReduced_of_isOpenImmersion ((IsPullback.of_hasPullback (pullback.fst p₂ p₁) (ptR (Xsh.τ₀, q.1) q.2)).flip.paste_vert hpb_p).flip.isoPullback.hom
  let ptQ (q : RMTwoTorsionIndex P × RMTwoTorsionIndex P × RMTwoTorsionIndex P) : Spec (.of ℂ) ⟶ Q := pullback.lift (ptR (Xsh.τ₀, q.1) q.2.1) (ptR (Xsh.τ₀, q.1 + q.2.1) q.2.2) (by rw [hptR_p₂, hptR_base])
  have hptQ_dense : IsDenseFamily ptQ := hptR_dense.of_fibres _ (pullback.fst p₂ p₁).isOpenMap fun q z hz ↦ let ⟨δ₃, hδ₃⟩ := h_surj_pt (Xsh.τ₀, q.1 + q.2) (z ≫ pullback.snd p₂ p₁) (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, hz, hptR_p₂]); ⟨(q.1, q.2, δ₃), pullback.hom_ext (by simp [ptQ, hz]) (by simp [ptQ, hδ₃])⟩
  let j_trans : Over.mk (pullback.fst p₂ p₁ ≫ p₁ ≫ U₀.hom) ⟶ U₀ ⊗ U₀ := CartesianMonoidalCategory.lift (Over.homMk (pullback.fst p₂ p₁ ≫ p₁) (Category.assoc _ _ _)) (Over.homMk (pullback.snd p₂ p₁ ≫ p₂) (by dsimp [U₀]; rw [Category.assoc, hp₂_over, ← Category.assoc, ← pullback.condition, Category.assoc, hp₂_over])); let : IsReduced (Over.mk (pullback.fst p₂ p₁ ≫ p₁ ≫ U₀.hom)).left := ‹IsReduced Q›
  obtain ⟨t_mor, ht_fac⟩ := New.exists_lift_of_dense_preimage j_R.left j_trans.left <| hptQ_dense.mono (Set.range_subset_iff.2 fun q ↦ ⟨ptR (Xsh.τ₀, q.1) (q.2.1 + q.2.2) (IsLocalRing.closedPoint ℂ),
    congrArg (fun f ↦ f (IsLocalRing.closedPoint ℂ)) <| congrArg Over.Hom.left <| show mkR (ptR (Xsh.τ₀, q.1) (q.2.1 + q.2.2)) (hptR_base _ _) ≫ j_R = (Over.homMk (ptQ q) (by change ptQ q ≫ pullback.fst p₂ p₁ ≫ p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = _; rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, hptR_base, ← Category.assoc, Xsh.ηU_eq]; exact (Csh.point _).w) : Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ Over.mk (pullback.fst p₂ p₁ ≫ p₁ ≫ U₀.hom)) ≫ j_trans by
      ext1; { rw [Category.assoc, Category.assoc, lift_fst, lift_fst]; apply Over.OverMorphism.ext; simp [mkR]; rw [← Category.assoc, pullback.lift_fst, hptR_base, hptR_base] }
      { rw [Category.assoc, Category.assoc, lift_snd, lift_snd]; apply Over.OverMorphism.ext; simp [mkR]; rw [← Category.assoc, pullback.lift_snd, hptR_p₂, hptR_p₂, add_assoc] }⟩)
  exact EquivalenceRelation.isEquivalenceRelation
    { right_cancellation := fun ⦃_⦄ _ _ h1 h2 ↦ h_rc _ _ h1 h2, r := r_mor, s := s_mor, c := PullbackCone.mk _ _ pullback.condition, isLimit := pullbackIsPullback p₂ p₁, t := t_mor, reflexivity₁ := hr1, reflexivity₂ := hr2,
      symmetry₁ := by simpa [j_R, j_swap] using hs_fac =≫ (fst U₀ U₀).left, symmetry₂ := by simpa [j_R, j_swap] using hs_fac =≫ (snd U₀ U₀).left, transitivity₁ := by simpa [j_R, j_trans] using ht_fac =≫ (fst U₀ U₀).left, transitivity₂ := by simpa [j_R, j_trans] using ht_fac =≫ (snd U₀ U₀).left }

/-- Existence of the 2-torsion translation morphism `p₂ : A_{U♯}[2] ⟶ U♯` forming a finite locally
free equivalence relation on `U♯` over `Spec O` with an `R`-stable affine open cover. -/
theorem exists_rmShiftedTwoTorsion_equivRel [Fintype (RMLevelIndex P e (r * r * n))]
    [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    ∃ (p₂ : (rmShiftedTwoTorsion Xsh).carrier ⟶ Xsh.U_sh.toScheme),
      p₂ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom =
        (rmShiftedTwoTorsion Xsh).structureMap ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom ∧
      IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap p₂ ∧
      HasRelStableAffineCover (rmShiftedTwoTorsion Xsh).structureMap p₂ ∧
      (∀ t : Xsh.U_sh.toScheme,
        (rmShiftedTwoTorsion Xsh).structureMap.finrank t = 2 ^ (2 * Module.finrank ℚ F)) ∧
      (∀ (p : HilbertHalfSpace F × RMTwoTorsionIndex P) (δ : RMTwoTorsionIndex P)
        (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
        (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU p),
        (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv
          ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) =
            Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by
              rw [Category.assoc, Over.w]; exact hy) →
        y ≫ p₂ = Xsh.ηU (p.1, p.2 + δ)) := by
  let R := (rmShiftedTwoTorsion Xsh).carrier; let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  have := (rmShiftedTwoTorsion Xsh).finite; have := (rmShiftedTwoTorsion Xsh).flat; have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation; have : IsReduced Csh.scheme.left := Csh.isSeparatingFamily.1; have : IsReduced Xsh.U_sh.toScheme := isReduced_of_isOpenImmersion Xsh.U_sh.ι; have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have h_fib_red (p : HilbertHalfSpace F × RMTwoTorsionIndex P) : IsReduced (pullback p₁ (Xsh.ηU p)) := have : Etale (Limits.pullback.snd p₁ (Xsh.ηU p)) := rmShiftedTwoTorsion_baseChange_etale Xsh p; (Limits.pullback.snd p₁ (Xsh.ηU p)).isReduced_of_smooth
  have : IsReduced R := isReduced_of_flat_of_isDense_finite p₁ Xsh.τ₀_dense fun δ ↦ h_fib_red _
  have h_ptR_ex (p : _) (δ : RMTwoTorsionIndex P) : ∃ y : Spec (.of ℂ) ⟶ R, ∃ hy : y ≫ p₁ = Xsh.ηU p, (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) = Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) :=
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p); have hw2 : (2 : ℕ) • hbc.pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) = 0 := by rw [← map_nsmul, ← map_nsmul, ((Xsh.u p).eq_zero_iff _).mp (by rw [Xsh.u_lattice]; exact two_smul_rmTwoTorsionLift_mem P p.1 δ), map_zero]
    let ⟨u, hu⟩ := (rmShiftedTwoTorsionι_aux Xsh).2.2.2 _ hw2; ⟨u.left, by simpa using u.w, hu.symm.trans (Over.OverMorphism.ext rfl)⟩
  let ptR p δ := (h_ptR_ex p δ).choose; have hptR_base p δ := (h_ptR_ex p δ).choose_spec.1; have hptR_eq p δ := (h_ptR_ex p δ).choose_spec.2
  have h_surj_pt (p : _) (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU p) : ∃ δ, y = ptR p δ := by
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p); let yT : (Over.map (Xsh.ηU p)).obj (𝟙_ _) ⟶ (rmShiftedTwoTorsion Xsh).toOver := Over.homMk y (by change y ≫ p₁ = _; rw [hy]; simp); obtain ⟨v, hv⟩ := (Xsh.u p).surjective (hbc.pointEquiv.symm (yT ≫ rmShiftedTwoTorsionι Xsh))
    have h2v : (2 : ℕ) • v ∈ rmLattice P p.1 := by rw [← Xsh.u_lattice p, (Xsh.u p).eq_zero_iff, map_nsmul]; apply hbc.pointEquiv.injective; rw [map_nsmul, LinearEquiv.map_zero, hv, hbc.pointEquiv.apply_symm_apply, ← comp_nsmul, (rmShiftedTwoTorsionι_aux Xsh).2.1, AddMonObj.comp_zero]
    obtain ⟨δ, hl⟩ := exists_rmTwoTorsionLift_sub_mem P p.1 h2v; have hv_eq : (Xsh.u p).expMap v = (Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ) := sub_eq_zero.mp <| by rw [← map_sub]; exact ((Xsh.u p).eq_zero_iff _).mp (by rw [Xsh.u_lattice]; exact hl)
    let rT : (Over.map (Xsh.ηU p)).obj (𝟙_ _) ⟶ (rmShiftedTwoTorsion Xsh).toOver := Over.homMk (ptR p δ) (by change ptR p δ ≫ p₁ = _; rw [hptR_base p δ]; simp); have := (rmShiftedTwoTorsionι_aux Xsh).1
    have h1 : yT ≫ rmShiftedTwoTorsionι Xsh = hbc.pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) := by rw [← hv_eq, hv, hbc.pointEquiv.apply_symm_apply]
    exact ⟨δ, congrArg Over.Hom.left ((cancel_mono (rmShiftedTwoTorsionι Xsh)).1 (show yT ≫ rmShiftedTwoTorsionι Xsh = rT ≫ rmShiftedTwoTorsionι Xsh from h1.trans ((hptR_eq p δ).trans (Over.OverMorphism.ext rfl))))⟩
  have hptR_dense : IsDenseFamily (fun q : RMTwoTorsionIndex P × RMTwoTorsionIndex P ↦ ptR (Xsh.τ₀, q.1) q.2) := Xsh.τ₀_dense.of_fibres _ p₁.isOpenMap fun δ y hy ↦ let ⟨δ', hδ'⟩ := h_surj_pt (Xsh.τ₀, δ) y hy; ⟨(δ, δ'), hδ'.symm⟩
  have h_map_pt (p : _) (δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU p)
      (hv : (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) = Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy)) : y ≫ (rmShiftedTranslateLevel Xsh).left = (Csh.point (p.1, p.2 + δ) ≫ Csh.incl).left := by
    have h_comp (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : y ≫ (rmShiftedTranslateCoord Xsh ω).left = (rmShiftedCoordPoint P he hn hr hr1 i ιO ω (p.1, p.2 + δ)).left := by
      let B := rmAutomorphyForm e (r * r * n) p.1; let zω := rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω; let u₀ := rmTwoTorsionLift P p.1 p.2; let u := rmTwoTorsionLift P p.1 δ; let u₁ := rmTwoTorsionLift P p.1 (p.2 + δ); let l := u₀ + u - u₁
      let c : ℂ := Complex.exp (-B u₀ (zω + u)) * rmMultiplier e (r * r * n) p.1 l * Complex.exp (B l (zω + u₁) + B l l / 2) * Complex.exp (B u₁ zω)
      have h_scale : (fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s (zω + u)) = c • fun s ↦ rmShiftedThetaCoord P e n r p.1 (p.2 + δ) s zω := by
        ext s; have h_add := New.apply_add_of_mem_thetaSpace (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr p.1 s) (rmTwoTorsionLift_add_sub_mem P p.1 p.2 δ) (zω + u₁)
        rw [rmShiftedThetaCoord, show zω + u + u₀ = zω + u₁ + l by dsimp [l]; abel, h_add]; simp only [Pi.smul_apply, smul_eq_mul, rmShiftedThetaCoord, c, B, zω, u₀, u, u₁]
        have h_exp1 : Complex.exp (B u₁ zω) * Complex.exp (-B u₁ zω) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        linear_combination (Complex.exp (-B u₀ (zω + u)) * rmMultiplier e (r * r * n) p.1 l * Complex.exp (B l (zω + u₁) + B l l / 2) * rmLevelThetaCoord P e n r p.1 s (zω + u₁)) * h_exp1.symm
      have h_sh' := (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords (v := fun s ↦ rmShiftedThetaCoord P e n r p.1 (p.2 + δ) s zω) (Spec.map (CommRingCat.ofHom ιO)) (Classical.choose_spec (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 p.1 (p.2 + δ) zω)).isUnit)).2
      have h_base : (y ≫ (rmShiftedTranslateCoord Xsh ω).left) ≫ prod.snd = (rmShiftedCoordPoint P he hn hr hr1 i ιO ω (p.1, p.2 + δ)).left ≫ prod.snd := by
        change y ≫ (rmShiftedTranslateCoord Xsh ω).left ≫ (Over.mk prod.snd).hom = _; rw [(rmShiftedTranslateCoord Xsh ω).w]; change y ≫ p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = _; rw [← Category.assoc, hy, ← Category.assoc, Xsh.ηU_eq]; exact ((Csh.point p).w).trans (rmShiftedCoordPoint P he hn hr hr1 i ιO ω (p.1, p.2 + δ)).w.symm
      exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords h_base (rmShiftedTranslateCoord_isHomogeneousCoords Xsh ω p y hy hv)
        (h_scale ▸ h_sh'.smul (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp [rmMultiplier])) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)).isUnit) (LineBundle.exists_landsIn _ _)
    let pt_O : Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ Over.mk (p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom) := Over.homMk y (by change y ≫ p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = _; rw [← Category.assoc, hy, ← Category.assoc, Xsh.ηU_eq]; exact (Csh.point p).w)
    exact congrArg Over.Hom.left (Pi.hom_ext (pt_O ≫ rmShiftedTranslateLevel Xsh) (Csh.point (p.1, p.2 + δ) ≫ Csh.incl) fun ω ↦ Over.OverMorphism.ext (by simp [rmShiftedTranslateLevel, pt_O, Csh.point_incl, h_comp ω]))
  let : IsReduced (Over.mk (p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)).left := ‹IsReduced R›
  obtain ⟨φ_left, hφ⟩ := New.exists_lift_of_dense_preimage Csh.incl.left (rmShiftedTranslateLevel Xsh).left (hptR_dense.mono (Set.range_subset_iff.2 fun q ↦ ⟨(Csh.point (Xsh.τ₀, q.1 + q.2)).left (IsLocalRing.closedPoint ℂ), congrArg (fun f ↦ f (IsLocalRing.closedPoint ℂ)) (h_map_pt (Xsh.τ₀, q.1) q.2 (ptR (Xsh.τ₀, q.1) q.2) (hptR_base _ _) (hptR_eq _ _)).symm⟩))
  let φ : Over.mk (p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom) ⟶ Csh.scheme := Over.homMk φ_left (by change φ_left ≫ Csh.scheme.hom = _; rw [← Csh.incl.w, reassoc_of% hφ]; simp [p₁])
  have hφ_ov : φ ≫ Csh.incl = rmShiftedTranslateLevel Xsh := Over.OverMorphism.ext hφ
  have h_in_U : ∀ x : R, φ.left x ∈ Xsh.U_sh := Xsh.twoTorsion_stable p₁ (rmShiftedTwoTorsionι Xsh) (rmShiftedTwoTorsionι_aux Xsh).2.1 φ fun ω ↦ by
    have hπ_eq : φ.left ≫ (Csh.proj ω).left = (rmShiftedTranslateCoord Xsh ω).left := by simpa [ReducedClosure.proj, rmShiftedTranslateLevel] using congrArg (fun g ↦ (g ≫ Pi.π (fun _ ↦ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))) ω).left) hφ_ov
    rw [levelCoordBundle, ← LineBundle.pull_comp, hπ_eq]; change (((hyperplaneBundle _).pull prod.fst).pull (rmShiftedEmbedToProj Xsh).left).pull _ = _; rw [rmShiftedEmbedToProj_pull Xsh]
  let p₂ : R ⟶ Xsh.U_sh.toScheme := IsOpenImmersion.lift Xsh.U_sh.ι φ.left fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨_, h_in_U x⟩, rfl⟩
  have hp₂_ι : p₂ ≫ Xsh.U_sh.ι = φ.left := IsOpenImmersion.lift_fac _ _ _; have hp₂_over : p₂ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = p₁ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom := by rw [← Category.assoc, hp₂_ι]; exact φ.w
  have hp₂_pt (p : _) (δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU p) (hv : (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ)) = Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy)) : y ≫ p₂ = Xsh.ηU (p.1, p.2 + δ) := by
    apply (cancel_mono Xsh.U_sh.ι).1; rw [Category.assoc, hp₂_ι, Xsh.ηU_eq]; apply (cancel_mono Csh.incl.left).1; rw [Category.assoc, show φ.left ≫ Csh.incl.left = (rmShiftedTranslateLevel Xsh).left from hφ, h_map_pt p δ y hy hv]; rfl
  have := mono_lift_rmShiftedTranslateLevel Xsh
  have hp₂_tr : p₂ ≫ Xsh.U_sh.ι ≫ Csh.incl.left = (rmShiftedTranslateLevel Xsh).left := by rw [← Category.assoc, hp₂_ι]; exact hφ
  have h_rc : ∀ {Z : Scheme} (a b : Z ⟶ R), a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b := fun a b h1 h2 ↦ (cancel_mono (prod.lift p₁ (rmShiftedTranslateLevel Xsh).left)).1
    (prod.hom_ext (by simpa using h1) (by simpa [Category.assoc, hp₂_tr] using h2 =≫ (Xsh.U_sh.ι ≫ Csh.incl.left)))
  have h0_p₂ (δ : RMTwoTorsionIndex P) : (Xsh.ηU (Xsh.τ₀, δ) ≫ (MonObj.one (X := (rmShiftedTwoTorsion Xsh).toOver)).left) ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ) := by
    refine (hp₂_pt (Xsh.τ₀, δ) 0 _ (by rw [Category.assoc]; erw [Over.w]; exact Category.comp_id _) ?_).trans (by rw [add_zero])
    rw [rmTwoTorsionLift_zero, (Xsh.u _).expMap.map_zero, LinearEquiv.map_zero]
    have h0 : (MonObj.one (X := (rmShiftedTwoTorsion Xsh).toOver)).left ≫ (rmShiftedTwoTorsionι Xsh).left = (0 : 𝟙_ _ ⟶ Xsh.A_U).left := by simpa only [Over.comp_left] using congrArg Over.Hom.left (rmShiftedTwoTorsionι_aux Xsh).2.2.1
    have hz : (0 : (Over.map (Xsh.ηU (Xsh.τ₀, δ))).obj (𝟙_ _) ⟶ Xsh.A_U) = toUnit _ ≫ (0 : 𝟙_ _ ⟶ Xsh.A_U) := (AddMonObj.comp_zero _).symm
    exact Over.OverMorphism.ext (by simp only [hz, Over.comp_left, Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom, ← h0, Over.homMk_left, Category.assoc]; erw [Category.id_comp])
  have h_equiv := rmShiftedTwoTorsion_isEquivalenceRelation Xsh p₂ hp₂_over h_rc h_fib_red hptR_base (fun p δ ↦ hp₂_pt p δ _ (hptR_base p δ) (hptR_eq p δ)) hptR_dense h_surj_pt h0_p₂
  have h_cov : HasRelStableAffineCover p₁ p₂ := by
    let := Fintype.ofFinite (RMLevelIndex P e (r ^ i * (r * r * n))); have : IsProper Csh.scheme.hom := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).1
    obtain ⟨j_cl, _, hj_snd, _⟩ := (isProjEmbedding_pi Csh.proj (fun _ ↦ isProjEmbedding_projSpace) Csh.hom_ext).exists_isClosedImmersion; let : Csh.scheme.left.Over (Spec (.of O)) := ⟨Csh.scheme.hom⟩; have : Csh.scheme.left.IsProjectiveOver O := isProjectiveOver_of_closed_in_projSpace_prod O _ j_cl hj_snd; exact hasRelStableAffineCover_of_isImmersion_isProjectiveOver O Xsh.U_sh.ι
  exact ⟨p₂, hp₂_over, h_equiv, h_cov, rmShiftedTwoTorsion_finrank Xsh, hp₂_pt⟩

end Lib.HilbertModularForms.Geometry.Engine
