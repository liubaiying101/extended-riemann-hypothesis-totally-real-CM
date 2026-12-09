module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.FiniteDescent
import Lib.BrumerStark.DyadicRW.CocycleBridgeLocalCoinf
import Lib.BrumerStark.DyadicRW.CocycleBridgeLocalEval
import Lib.BrumerStark.DyadicRW.CocycleBridgeLocalRigid
import Lib.BrumerStark.DyadicRW.CoinflationDescent

/-!
# Local coboundary condition for the cocycle-dual splitting map (DKSW §4.6)

Let `F ⊆ H ⊆ E ⊆ L` with `E / F` Galois, and let `κ : Gal(L/F) → N` be a `1`-cocycle which
factors through `Gal(E/F)`. The map `f_κ : 𝔒_H → N` of `exists_splittingHom_of_cocycle` is built
from the class-formation coinflation `(V_E)_{Gal(E/H)} ≃ V_H`
(`exists_coinflation_splittingEquiv_strong`), an identification `ψ_H` of the Tate splitting
module of the layer of `H` with `𝔒_H`, and the cocycle `κ` viewed as a homomorphism
`Φ : I_{Gal(E/F)} → N`.

`cocycleBridge_localCoboundary` states the local compatibility: on the image of the local
splitting map `C.ψ v`, `f_κ` agrees with `y ↦ ι(proj y) • (x' + n_v)` whenever `κ` is the
coboundary of `x'` on the decomposition group `D_Q`, for some global `c_v ∈ C_H` with
`n_v = f_κ(c_v)`.

Mathematically this follows from a local coinflation `(V_{E_{w'}})_{Gal(E_{w'}/H_w)} ≃ V_{H_w}`
compatible with the local-to-global splitting maps for `E` and `H`, together with the rigidity
`H¹(D_w, C_H) = 0`, which absorbs the choice of `C.ψ v` into `c_v`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

/-- **Existence of a descended local splitting map** (the remaining input for
`cocycleBridge_localCoboundary`). For a prime `Q` of `L` above `w ∣ v`, there is a local-to-global
splitting map `ψ' : V_w → 𝔒_H` with the same `incl`/`proj` compatibilities as the maps of a
`DyadicPlaceChoice`, on which `f` is `y ↦ ι(proj y) • x'` whenever `κ|_{D_Q}` is the coboundary of
`x'`. It is obtained by descending an `E`-level local-to-global splitting map at `Q ∩ E` along the
local coinflation `V_{Q ∩ E} → V_w` and the global coinflation `𝔒_E → 𝔒_H`. -/
theorem cocycleBridge_exists_descent
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (ψH : tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
      Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
        (globalSplittingModule F H))
    (hψH_bij : Function.Bijective ψH.hom)
    (hψH_inc : ∀ a, ψH.hom ((tateSplittingIncl (globalClassFormation F) _).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a)))
    (hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψH.hom x) =
      (augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
        ((tateSplittingProj (globalClassFormation F) _).hom x))
    (e : SplittingCoinvariants (globalClassFormation F) T ≃+
      (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V)
    (he₁ : ∀ a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).top,
      e (Representation.Coinvariants.mk _ ((tateSplittingIncl (globalClassFormation F) _).hom a)) =
        (tateSplittingIncl (globalClassFormation F) _).hom ((kernelLayer T).norm (globalFormation F) a))
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
        (v : (tateSplittingModule (globalClassFormation F) _).V),
      e (Representation.Coinvariants.mk _
          ((tateSplittingModule (globalClassFormation F) _).ρ g v)) =
        (tateSplittingModule (globalClassFormation F) _).ρ (T.galHom g)
          (e (Representation.Coinvariants.mk _ v)))
    (he₃ : ∀ (a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
        (w : SplittingCoinvariants (globalClassFormation F) T),
      ((splittingNormCoinvariantsToInvariants (globalClassFormation F) T) w).1 =
          (tateSplittingIncl (globalClassFormation F) _).hom ((T.repHom (globalFormation F)).hom a) →
        e w = (tateSplittingIncl (globalClassFormation F) _).hom a)
    (he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v)))
    (Φ : (Rep.augmentationIdeal ℤ
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).V →+ N)
    (hΦ : ∀ g : L ≃ₐ[F] L, Φ (univCocycleOne _
      ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm
        (AlgEquiv.restrictNormalHom E g))) = κ g)
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N)
    (hf : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (ψH.hom (e (Representation.Coinvariants.mk _ v)))) =
        Φ ((tateSplittingProj (globalClassFormation F) _).hom v)) 
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    ∃ ψ' : Rep.res (HeightOneSpectrum.decompositionHom v w)
        (localSplittingModule (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H),
      (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ' =
        localUnitsToIdeleClass (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
            (Rep.splittingModuleIncl _ _) ∧
      ψ' ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype ∧
      ∀ x' : N, (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
          κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
        ∀ x : (localSplittingModule (F := F) (H := H) v w).V,
          f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) =
            splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) •
              x' := by
  have _ : _ ∧ _ ∧ _ := ⟨hκ, hψH_bij, he₁⟩
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hQ
    apply w.ne_bot
    rw [Ideal.LiesOver.over (P := Q) (p := w.asIdeal), hQ, Ideal.under_def,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 H) (𝓞 L))]
  let Q_h1 : HeightOneSpectrum (𝓞 L) := ⟨Q, ‹Q.IsPrime›, hQ_ne_bot⟩
  let w' : HeightOneSpectrum (𝓞 E) := Q_h1.under (𝓞 E)
  have hQw' : Q.LiesOver w'.asIdeal := ⟨rfl⟩
  have hw'w : w'.asIdeal.LiesOver w.asIdeal := by
    refine ⟨Ideal.ext fun x ↦ ?_⟩
    change x ∈ w.asIdeal ↔
      algebraMap (𝓞 H) (𝓞 E) x ∈ Ideal.comap (algebraMap (𝓞 E) (𝓞 L)) Q
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 H) (𝓞 E) (𝓞 L)]
    exact Ideal.ext_iff.mp (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)) x
  have hw'v : w'.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans w'.asIdeal w.asIdeal v.asIdeal
  obtain ⟨Coinf, hC_eq, hC_proj, hC_ext, hC_v⟩ :=
    cocycleBridge_exists_coinf F H E T γ₀ hγ₀ ψH hψH_inc hψH_proj e he₂ he₃ he₄
  have hCf (y : (globalSplittingModule F E).V) :
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf y)) =
        Φ ((augIdealMap (k := ℤ)
          (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm.toMonoidHom).hom
          ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y)) := by
    obtain ⟨v_tate, hv_eq, hv_proj⟩ := hC_v y
    rw [hv_eq, hf v_tate, hv_proj]
  obtain ⟨ψE, hψE_incl, hψE_proj⟩ := exists_localToGlobalSplittingMap (F := F) (H := E) v w'
  obtain ⟨ψ', π, hπ_surj, hψ'_π, hψ'_incl, hψ'_proj⟩ :=
    coinf_descend_localSplittingMap v w w' Coinf hC_eq hC_proj hC_ext ψE hψE_incl hψE_proj
  refine ⟨ψ', hψ'_incl, hψ'_proj, fun x' hx' y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ_surj y
  rw [hψ'_π]
  exact cocycleBridge_eval_descent F H L E N κ Φ hΦ f Coinf hC_proj hCf v w' Q ψE hψE_proj
    x' hx' x

/-- **Local coboundary condition for the cocycle-dual splitting map.** Hypotheses describe the
construction of `f` in `exists_splittingHom_of_cocycle_aux`: `T` refines the layer of `H` to the
layer of `E`, `γ₀` matches the two embeddings of `H` into `Fˢᵉᵖ`, `ψH` identifies the Tate
splitting module of the layer of `H` with `𝔒_H` (twisted by `γ₀⁻¹` on `C_H`), `e` is the
coinflation of `exists_coinflation_splittingEquiv_strong`, and `f ∘ ψH ∘ e ∘ mk = Φ ∘ proj`
where `Φ : I_{Gal(E/F)} → N` corresponds to `κ`. -/
theorem cocycleBridge_localCoboundary
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (C : DyadicPlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (ψH : tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
      Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
        (globalSplittingModule F H))
    (hψH_bij : Function.Bijective ψH.hom)
    (hψH_inc : ∀ a, ψH.hom ((tateSplittingIncl (globalClassFormation F) _).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a)))
    (hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψH.hom x) =
      (augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
        ((tateSplittingProj (globalClassFormation F) _).hom x))
    (e : SplittingCoinvariants (globalClassFormation F) T ≃+
      (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V)
    (he₁ : ∀ a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).top,
      e (Representation.Coinvariants.mk _ ((tateSplittingIncl (globalClassFormation F) _).hom a)) =
        (tateSplittingIncl (globalClassFormation F) _).hom ((kernelLayer T).norm (globalFormation F) a))
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
        (v : (tateSplittingModule (globalClassFormation F) _).V),
      e (Representation.Coinvariants.mk _
          ((tateSplittingModule (globalClassFormation F) _).ρ g v)) =
        (tateSplittingModule (globalClassFormation F) _).ρ (T.galHom g)
          (e (Representation.Coinvariants.mk _ v)))
    (he₃ : ∀ (a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
        (w : SplittingCoinvariants (globalClassFormation F) T),
      ((splittingNormCoinvariantsToInvariants (globalClassFormation F) T) w).1 =
          (tateSplittingIncl (globalClassFormation F) _).hom ((T.repHom (globalFormation F)).hom a) →
        e w = (tateSplittingIncl (globalClassFormation F) _).hom a)
    (he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v)))
    (Φ : (Rep.augmentationIdeal ℤ
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).V →+ N)
    (hΦ : ∀ g : L ≃ₐ[F] L, Φ (univCocycleOne _
      ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm
        (AlgEquiv.restrictNormalHom E g))) = κ g)
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N)
    (hf : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (ψH.hom (e (Representation.Coinvariants.mk _ v)))) =
        Φ ((tateSplittingProj (globalClassFormation F) _).hom v)) :
    ∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
        [Q.LiesOver (C.wFin v).1.asIdeal],
      letI : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
      ∃ c_v : IdeleClassGroup (𝓞 H) H,
        let n_v : N := f (repHomAsLinear
          (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
        ∀ x' : N,
          (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
            κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
          ∀ x : (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V,
            let y : (globalSplittingModule F H).ρ.asModule :=
              (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)
            f y = splittingToGroupRing F H y • (x' + n_v) := by
  intro v Q _ _
  let : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
  obtain ⟨ψ', hi', hp', hψ'⟩ := cocycleBridge_exists_descent F H N L κ hκ E T γ₀ hγ₀ ψH hψH_bij
    hψH_inc hψH_proj e he₁ he₂ he₃ he₄ Φ hΦ f hf v (C.wFin v).1 Q
  obtain ⟨c_v, hc⟩ := cocycleBridge_local_of_descent F H v (C.wFin v).1 N f _ (C.ψ v) ψ'
    ((C.ψ_incl v).trans hi'.symm) (C.ψ_proj v) hp' hψ'
  exact ⟨c_v, fun x' hx' x ↦ hc x' hx' x⟩

end Lib.BrumerStark.DyadicRW
