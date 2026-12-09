module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleTorsion
public import Lib.NumberTheory.SemistableReduction.RMDichotomy
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.EllDivisible
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorusRM
import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleDescent
import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleHelpers
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Adapter Discharging `EllDivisibleTateRankProp`

Discharges `RMDichotomy.EllDivisibleTateRankProp` from `ChevalleyLite`, `EllDivisible`,
`EllDivisibleHelpers`, `EllDivisibleDescent`, and `EllDivisibleTorsion`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

private def liftPointHom {k Kbar : Type} [Field k] [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] :
    GeomPoints k G →+ Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G) where
  toFun x := Additive.ofMul (algClosureLiftOver k Kbar ≫ Additive.toMul x)
  map_zero' := Additive.toMul.injective (by simp [Hom.one_def])
  map_add' _ _ := Additive.toMul.injective (by simp [Hom.mul_def, comp_lift_assoc])

private def prodPointsEquiv {k L : Type} [Field k] [Field L] [Algebra k L]
    (T U : Over (Spec (.of k))) [GrpObj T] [IsCommMonObj T] [GrpObj U] [IsCommMonObj U]
    [IsCommMonObj (T ⊗ U)] :
    Additive (Over.mk (Spec.algebraMap k L) ⟶ T ⊗ U) ≃+
      Additive (Over.mk (Spec.algebraMap k L) ⟶ T) × Additive (Over.mk (Spec.algebraMap k L) ⟶ U) where
  toFun x := (overPointMap (fst T U) x, overPointMap (snd T U) x)
  invFun p := Additive.ofMul (lift (Additive.toMul p.1) (Additive.toMul p.2))
  left_inv x := Additive.toMul.injective (CartesianMonoidalCategory.hom_ext _ _ (by simp [overPointMap]) (by simp [overPointMap]))
  right_inv p := Prod.ext (Additive.toMul.injective (by simp [overPointMap])) (Additive.toMul.injective (by simp [overPointMap]))
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

private lemma isCommMonObj_of_tensor_adapter {S : Scheme} (G H : Over S) [GrpObj G] [GrpObj H]
    [IsCommMonObj (G ⊗ H)] : IsCommMonObj G ∧ IsCommMonObj H := by
  rw [isCommMonObj_iff_isMulCommutative, isCommMonObj_iff_isMulCommutative]
  exact ⟨fun _ ↦ ⟨⟨fun x y ↦ by simpa using congrArg (· ≫ fst G H) (mul_comm (lift x (1 : _ ⟶ H)) (lift y (1 : _ ⟶ H)))⟩⟩,
    fun _ ↦ ⟨⟨fun x y ↦ by simpa using congrArg (· ≫ snd G H) (mul_comm (lift (1 : _ ⟶ G) x) (lift (1 : _ ⟶ G) y))⟩⟩⟩

private lemma tateModule_finrank_algClosure_eq {k : Type} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [IsSeparated G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver) (hq_surj : Surjective q.hom.hom.left)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))
    (hMul : MulByDegree k B)
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Module.finrank ℤ_[ℓ] (TateModule ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G))) =
      torusDim k T + 2 * Module.finrank k B.TangentSpace := by
  let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q
  let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  have ⟨_, _⟩ := isCommMonObj_of_tensor_adapter T.obj.obj.X U.obj.obj.X
  let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
  have hinj_inc : Function.Injective (overPointMap (Kbar := Kbar) inc) := fun x y h ↦
    Additive.toMul.injective ((cancel_mono e.inv.hom.hom).mp ((cancel_mono (Limits.kernel.ι q).hom.hom).mp
      (by simpa [overPointMap, inc, ← Category.assoc] using congrArg Additive.toMul h)))
  obtain ⟨_, hexK, hsurjK⟩ := chevalley_geomPoints_exact k G hq_surj e
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ hℓ (by simp [h])
  have hlftB : LocallyOfFiniteType B.toOver.hom := inferInstance
  have hcard (n : ℕ) : Nat.card (TateModuleLevel ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G)) n) =
      (ℓ ^ n) ^ (torusDim k T + 2 * Module.finrank k B.TangentSpace) := by
    have hinjG : Function.Injective (liftPointHom (Kbar := Kbar) G) := fun x y h ↦ by
      have := epi_algClosureLiftOver k Kbar
      exact Additive.toMul.injective ((cancel_epi (algClosureLiftOver k Kbar)).mp (congrArg Additive.toMul h))
    have hsurj_tor (x : Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G)) (hx : ℓ ^ n • x = 0) :
        ∃ x₀ : GeomPoints k G, liftPointHom (Kbar := Kbar) G x₀ = x := by
      let yB := overPointMap q.hom.hom x
      have hyB : ℓ ^ n • yB = 0 := by rw [← map_nsmul, hx, map_zero]
      obtain ⟨hfin, -, -⟩ := hMul (ℓ ^ n) (by simp [hℓ])
      let _ := hfin
      let mulF : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy ((ℓ ^ n : ℕ) : ℤ)).hom.hom
      have : IsFinite (Limits.kernel mulF).X.hom := GroupScheme.isFinite_kernel_hom mulF
      have hyB1 : Additive.toMul yB ≫ mulF.hom.hom = 1 := Additive.ofMul.injective (by
        change Additive.ofMul (Additive.toMul yB ≫ AbelianVariety.Hom.toOverHom (B.mulBy ((ℓ ^ n : ℕ) : ℤ))) = 0
        rw [abelianVariety_mulBy_nsmul, hyB])
      let eKer := GroupScheme.kernelPointsMulEquiv mulF (Over.mk (Spec.algebraMap k Kbar))
      obtain ⟨yK₀, hyK₀⟩ := finite_scheme_points_algClosure (Limits.kernel mulF).X Kbar (eKer.symm ⟨Additive.toMul yB, hyB1⟩)
      let yB₀ : GeomPoints k B.toOver := Additive.ofMul (yK₀ ≫ (Limits.kernel.ι mulF).hom.hom)
      have hyB₀_lift : liftPointHom (Kbar := Kbar) B.toOver yB₀ = yB := Additive.toMul.injective (by
        change algClosureLiftOver k Kbar ≫ yK₀ ≫ (Limits.kernel.ι mulF).hom.hom = Additive.toMul yB
        rw [← Category.assoc, ← hyK₀, ← TauCeti.GroupScheme.coe_kernelPointsMulEquiv_apply]
        exact congrArg Subtype.val (eKer.apply_symm_apply _))
      have hyB₀_tor : ℓ ^ n • yB₀ = 0 := Additive.toMul.injective (by
        have := epi_algClosureLiftOver k Kbar
        apply (cancel_epi (algClosureLiftOver k Kbar)).mp
        have h1 : liftPointHom (Kbar := Kbar) B.toOver (ℓ ^ n • yB₀) = 0 := by
          rw [map_nsmul, hyB₀_lift, hyB]
        simpa [liftPointHom] using congrArg Additive.toMul h1)
      obtain ⟨g₀, hg₀⟩ := hsurjK yB₀
      obtain ⟨w₀, hw₀⟩ := (hexK (ℓ ^ n • g₀)).mp (by rw [map_nsmul, hg₀, hyB₀_tor])
      let pK := prodPointsEquiv T.obj.obj.X U.obj.obj.X (L := AlgebraicClosure k)
      obtain ⟨t₁, ht₁⟩ := ((torus_geomPoints_ell_surjective k T hT hℓpos).iterate n) (pK w₀).1
      obtain ⟨u₁, hu₁⟩ := (unipotent_geomPoints_pow_ell_bijective k U hU hℓ n).2 (pK w₀).2
      let k₀ := pK.symm (t₁, u₁)
      have hk₀ : ℓ ^ n • k₀ = w₀ := pK.injective (by
        rw [map_nsmul, AddEquiv.apply_symm_apply, Prod.smul_mk]
        have hpow : ∀ {M : Type} [AddCommMonoid M] (m : ℕ) (z : M), (nsmulAddMonoidHom ℓ)^[m] z = ℓ ^ m • z := by
          intro M _ m z
          induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', ih, nsmulAddMonoidHom_apply, ← mul_smul, pow_succ']
        exact Prod.ext (by rw [← hpow n t₁]; exact ht₁) (by change (nsmulAddMonoidHom (ℓ ^ n)) u₁ = (pK w₀).2; exact hu₁))
      let g₁ := g₀ - geomPointsMap k inc k₀
      have hg₁_tor : ℓ ^ n • g₁ = 0 := by
        rw [smul_sub, ← map_nsmul, hk₀, hw₀, sub_self]
      have hg₁_q : geomPointsMap k q.hom.hom g₁ = yB₀ := by
        rw [map_sub, hg₀, (hexK _).mpr ⟨k₀, rfl⟩, sub_zero]
      let d := x - liftPointHom (Kbar := Kbar) G g₁
      have hd_q : overPointMap q.hom.hom d = 0 := by
        rw [map_sub, show overPointMap q.hom.hom (liftPointHom (Kbar := Kbar) G g₁) =
          liftPointHom (Kbar := Kbar) B.toOver (geomPointsMap k q.hom.hom g₁) from
          Additive.toMul.injective (by simp [liftPointHom, overPointMap, geomPointsMap, Category.assoc]),
          hg₁_q, hyB₀_lift, sub_self]
      have hd_tor : ℓ ^ n • d = 0 := by rw [smul_sub, hx, ← map_nsmul, hg₁_tor, map_zero, sub_self]
      obtain ⟨wd, hwd⟩ := ((chevalley_kbar_exact q hq_surj e Kbar).1 d).mp hd_q
      have hwd_tor : ℓ ^ n • wd = 0 := hinj_inc (by rw [map_nsmul, hwd, hd_tor, map_zero])
      let pKb := prodPointsEquiv T.obj.obj.X U.obj.obj.X (L := Kbar)
      have htd_tor : ℓ ^ n • (pKb wd).1 = 0 := by
        have := congrArg (fun z ↦ (pKb z).1) hwd_tor; rwa [map_nsmul, map_zero] at this
      have hud_tor : ℓ ^ n • (pKb wd).2 = 0 := by
        have := congrArg (fun z ↦ (pKb z).2) hwd_tor; rwa [map_nsmul, map_zero] at this
      have hud0 : (pKb wd).2 = 0 := unipotent_kbar_pow_ell_eq_one U hU Kbar hℓ n _ hud_tor
      obtain ⟨td₀, htd₀⟩ := torus_kbar_torsion_lifts T hT Kbar n (pKb wd).1 htd_tor
      let wd₀ := pK.symm (td₀, 0)
      refine ⟨g₁ + geomPointsMap k inc wd₀, ?_⟩
      have hwd_lift : liftPointHom (Kbar := Kbar) _ wd₀ = wd := pKb.injective (Prod.ext
        (Additive.toMul.injective (by
          change (algClosureLiftOver k Kbar ≫ lift (Additive.toMul td₀) (Additive.toMul (0 : Additive _))) ≫ fst _ _ =
            Additive.toMul (pKb wd).1
          rw [Category.assoc, lift_fst]
          exact congrArg Additive.toMul htd₀))
        (by
          rw [hud0]
          exact Additive.toMul.injective (by
            change (algClosureLiftOver k Kbar ≫ lift (Additive.toMul td₀) (Additive.toMul (0 : Additive _))) ≫ snd _ _ = 1
            rw [Category.assoc, lift_snd, show Additive.toMul (0 : Additive (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ U.obj.obj.X)) = 1 from rfl,
              MonObj.comp_one])))
      rw [map_add, show liftPointHom (Kbar := Kbar) G (geomPointsMap k inc wd₀) = overPointMap inc (liftPointHom (Kbar := Kbar) _ wd₀) from
        Additive.toMul.injective (by simp [liftPointHom, overPointMap, geomPointsMap, Category.assoc]),
        hwd_lift, hwd, show d = x - liftPointHom (Kbar := Kbar) G g₁ from rfl]
      abel
    let eLev : TateModuleLevel ℓ (GeomPoints k G) n ≃
        TateModuleLevel ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G)) n :=
      Equiv.ofBijective
        (fun a ↦ ⟨liftPointHom (Kbar := Kbar) G a.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff).mp a.2, map_zero]⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hinjG (congrArg Subtype.val h)),
         fun b ↦ by
           obtain ⟨a₀, ha₀⟩ := hsurj_tor b.1 ((AddSubgroup.torsionBy.nsmul_iff).mp b.2)
           refine ⟨⟨a₀, (AddSubgroup.torsionBy.nsmul_iff).mpr (hinjG (by rw [map_nsmul, ha₀, map_zero, (AddSubgroup.torsionBy.nsmul_iff).mp b.2]))⟩, Subtype.ext ha₀⟩⟩
    obtain ⟨t, ⟨et⟩⟩ := exists_torus_split_algClosure k T hT
    rw [← Nat.card_congr eLev, torusDim_eq_of_algClosure_iso T hT et]
    exact natCard_tateModuleLevel_chevalley k G hq_surj hT hU e hMul ⟨et⟩ hℓ n
  exact TateModule.finrank_eq_of_natCard hcard

/-- Discharges `RMDichotomy.EllDivisibleTateRankProp` from `ChevalleyLite`, `EllDivisible`,
`EllDivisibleHelpers`, `EllDivisibleDescent`, and `EllDivisibleTorsion`. -/
theorem ellDivisibleTateRankProp_rm :
    Lib.NumberTheory.SemistableReduction.EllDivisibleTateRankProp := by
  intro k _ _ _ G _ _ g _ _ _ _ _ _ Kbar _ _ _ ℓ _ hℓ hChev hMul
  obtain ⟨B, q, T, U, hflat, hsurj, hT, hU, ⟨e⟩⟩ := hChev
  let t := torusDim k T
  let a := Module.finrank k B.TangentSpace
  let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  let _ : T1Space (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (T1Space (Spec (.of k)))
  have hcl : IsClosed ({η[G].left cp} : Set G.left) := by
    have : IsClosedImmersion η[G].left :=
      η[G].left.isClosedImmersion_of_comp_eq_id (by rw [← Over.tensorUnit_hom]; exact Over.w η[G])
    rw [← Set.image_singleton]
    exact this.isClosedEmbedding.isClosedMap _ isClosed_singleton
  have : GeometricallyIntegral G.hom := Smooth.geometricallyIntegral G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have hgG : (Order.coheight (η[G].left cp) : WithBot ℕ∞) = (g : WithBot ℕ∞) := by
    rw [← ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed G.hom hcl,
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := g) G.hom]
  have hsum := coheight_zeroPoint_chevalley_add G q hflat hT hU e
  rw [hgG, coheight_zeroPoint_abelianVariety B, coheight_zeroPoint_torus T hT] at hsum
  have hcoU_ne : Order.coheight (η[U.obj.obj.X].left cp) ≠ ⊤ := fun htop ↦ by
    have h1 := hsum
    rw [htop] at h1
    change ((g : ℕ∞) : WithBot ℕ∞) = ((↑a + ↑t + ⊤ : ℕ∞) : WithBot ℕ∞) at h1
    have h2 : (g : ℕ∞) = (a + t : ℕ∞) + ⊤ := WithBot.coe_inj.mp h1
    rw [add_top] at h2
    exact ENat.natCast_ne_top g h2
  let u : ℕ := (Order.coheight (η[U.obj.obj.X].left cp)).toNat
  have hu_coe : (u : ℕ∞) = Order.coheight (η[U.obj.obj.X].left cp) := ENat.natCast_toNat hcoU_ne
  have htuag : t + u + a = g := by
    rw [← hu_coe] at hsum
    have h1 : (g : ℕ∞) = (a + t + u : ℕ) := by exact_mod_cast hsum
    have h2 : g = a + t + u := Nat.cast_injective h1
    omega
  refine ⟨t, u, a, htuag,
    tateModule_finrank_algClosure_eq G q hsurj hT hU e (hMul B) Kbar ℓ hℓ,
    fun ⟨ht0, hu0⟩ ↦ isProper_of_t_zero_u_zero G q hflat hsurj hT hU e ht0 (by rw [← hu_coe, hu0]; rfl)⟩

end Lib.HilbertModularForms.Geometry.Engine.Compactification
