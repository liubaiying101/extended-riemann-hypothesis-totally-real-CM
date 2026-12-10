module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Étaleness of multiplication by `m` and descent of `MulByDegree`

Proves that for an abelian variety `B` over a field `k` and `m : ℕ` with `(m : k) ≠ 0`,
if `[m] : B ⟶ B` is finite and surjective (in particular, an isogeny), then `[m]` is étale.
Also proves base-change descent of `MulByDegree` from `AlgebraicClosure k` to `k`.

## Main results

* `Lib.AlgebraicGeometry.AbelianVariety.etale_mulBy_of_isFinite_of_surjective`: finite surjective
  multiplication by `m` with `(m : k) ≠ 0` is étale.
* `Lib.AlgebraicGeometry.AbelianVariety.etale_mulBy_of_isIsogeny`: isogeny version of the above.
* `Lib.AlgebraicGeometry.AbelianVariety.mulByDegree_of_baseChange_algClosure`: descent of
  `MulByDegree` from `AlgebraicClosure k` to `k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom
open TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AbelianVariety

private lemma formallyUnramified_kernel_mulBy {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (m : ℕ) (hm : (m : k) ≠ 0) :
    FormallyUnramified
      (Limits.kernel ((B.mulBy (m : ℤ)).hom.hom : Grp.mk B.toOver ⟶ Grp.mk B.toOver)).X.hom := by
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  let K := Limits.kernel f
  refine FormallyUnramified.of_hom_ext K.X.hom fun R S φ hφ_surj hφ_ker g₁ g₂ hcomp hg ↦ ?_
  -- View `B.toOver` as an additive commutative group object for `New.IsInfinitesimal`.
  let : AddGrpObj B.toOver :=
    { zero := MonObj.one (X := B.toOver)
      add := MonObj.mul (X := B.toOver)
      neg := GrpObj.inv (X := B.toOver)
      zero_add := MonObj.one_mul (X := B.toOver)
      add_zero := MonObj.mul_one (X := B.toOver)
      add_assoc := MonObj.mul_assoc (X := B.toOver)
      left_neg := GrpObj.left_inv (X := B.toOver)
      right_neg := GrpObj.right_inv (X := B.toOver) }
  let : IsCommAddMonObj B.toOver := { add_comm := IsCommMonObj.mul_comm (X := B.toOver) }
  have hsq : New.IsSqZeroExt φ :=
    { coe_surjective := hφ_surj
      mul_eq_zero := fun {a b} ha hb ↦ by
        have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul ha hb
        rwa [hφ_ker, Ideal.mem_bot] at hab }
  let t : Spec R ⟶ Spec (.of k) := g₁ ≫ K.X.hom
  let x₁ : Over.mk t ⟶ K.X := Over.homMk g₁ rfl
  let x₂ : Over.mk t ⟶ K.X := Over.homMk g₂ hg.symm
  let z : Over.mk t ⟶ K.X := x₁ * x₂⁻¹
  let y : Over.mk t ⟶ B.toOver := z ≫ (Limits.kernel.ι f).hom.hom
  let j : Over.mk (Spec.map φ ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map φ) rfl
  have hjx : j ≫ x₁ = j ≫ x₂ := Over.OverMorphism.ext hcomp
  have hjz : j ≫ z = 1 := by
    simp only [z, MonObj.comp_mul, GrpObj.comp_inv, hjx, mul_inv_cancel]
  have h_inf : New.IsInfinitesimal φ y := by
    change j ≫ y = 1
    calc j ≫ y = (j ≫ z) ≫ (Limits.kernel.ι f).hom.hom := (Category.assoc _ _ _).symm
      _ = 1 ≫ (Limits.kernel.ι f).hom.hom := by rw [hjz]
      _ = 1 := by
        rw [CategoryTheory.Hom.one_def, Category.assoc, IsMonHom.one_hom,
          CategoryTheory.Hom.one_def]
  have hf_pow : f.hom.hom = (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ m := by
    have hpow : ∀ n : ℕ, AbelianVariety.Hom.toOverHom ((𝟙 B : B ⟶ B) ^ n) =
        (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ n := by
      intro n
      induction n with
      | zero => exact AbelianVariety.Hom.toOverHom_one
      | succ n ih =>
        rw [pow_succ, AbelianVariety.Hom.toOverHom_mul, ih,
          AbelianVariety.Hom.toOverHom_id, pow_succ]
    change AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ)) = _
    rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast]
    exact hpow m
  have h_nsmul : m • y = (0 : Over.mk t ⟶ B.toOver) := by
    have h_eq : ∀ n : ℕ, n • y = y ^ n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [succ_nsmul, pow_succ]; exact congrArg (· * y) ih
    have hy_pow : y ^ m = y ≫ f.hom.hom := by
      let ψ : (B.toOver ⟶ B.toOver) →* (Over.mk t ⟶ B.toOver) :=
        { toFun := (y ≫ ·)
          map_one' := MonObj.comp_one y
          map_mul' := fun u v ↦ MonObj.comp_mul y u v }
      have hy1 : ψ (𝟙 B.toOver) = y := Category.comp_id y
      rw [hf_pow, ← hy1, ← ψ.map_pow]
      rfl
    rw [h_eq m, hy_pow]
    dsimp only [y]
    rw [Category.assoc, TauCeti.GroupScheme.kernel_ι_comp_hom, MonObj.comp_one]
    rfl
  have hm_unit : IsUnit (m : R) := by
    let α : CommRingCat.of k ⟶ R := Spec.homEquiv t
    have : (m : R) = α (m : k) := by simp
    rw [this]
    exact (Ne.isUnit hm).map α.hom
  have hd : SmoothOfRelativeDimension (Module.finrank k B.TangentSpace) B.toOver.hom :=
    AbelianVariety.smoothOfRelativeDimension_finrank_tangentSpace B
  let s : Spec (.of k) ⟶ Spec (.of k) := 𝟙 _
  let a : Over.mk t ⟶ Over.mk s := Over.homMk t (Category.comp_id t)
  have hy_zero : y = (0 : Over.mk t ⟶ B.toOver) :=
    (h_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (h := hsq) hd a m).1
      hm_unit h_nsmul
  have hz_one : z = 1 := by
    have hy1 : z ≫ (Limits.kernel.ι f).hom.hom = 1 := hy_zero
    have h1 : (1 : Over.mk t ⟶ K.X) ≫ (Limits.kernel.ι f).hom.hom =
        (1 : Over.mk t ⟶ B.toOver) := by
      rw [CategoryTheory.Hom.one_def, Category.assoc, IsMonHom.one_hom, CategoryTheory.Hom.one_def]
    exact TauCeti.GroupScheme.kernel_hom_ext (hy1.trans h1.symm)
  have hx_eq : x₁ = x₂ := eq_of_mul_inv_eq_one hz_one
  exact congrArg Over.Hom.left hx_eq

/-- Multiplication by `m : ℕ` with `(m : k) ≠ 0` on an abelian variety over `k` is étale
whenever it is finite and surjective. -/
theorem etale_mulBy_of_isFinite_of_surjective {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (m : ℕ) (hm : (m : k) ≠ 0)
    [IsFinite (B.mulBy (m : ℤ)).hom.hom.hom.hom.left]
    [Surjective (B.mulBy (m : ℤ)).hom.hom.hom.hom.left] :
    Etale (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := by
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  have : Surjective (AbelianVariety.Hom.toSchemeHom (B.mulBy (m : ℤ))) := ‹_›
  have hflat : Flat f.hom.hom.left :=
    TauCeti.AlgebraicGeometry.AbelianVariety.flat_of_surjective (B.mulBy (m : ℤ))
  have hlfp : LocallyOfFinitePresentation f.hom.hom.left := by
    have : LocallyOfFinitePresentation (f.hom.hom.left ≫ B.toOver.hom) := by
      rw [Over.w f.hom.hom]
      infer_instance
    exact locallyOfFinitePresentation_of_comp f.hom.hom.left B.toOver.hom
  have : Flat (Limits.kernel f).X.hom := TauCeti.GroupScheme.flat_kernel_hom f
  have : LocallyOfFinitePresentation (Limits.kernel f).X.hom :=
    TauCeti.GroupScheme.locallyOfFinitePresentation_kernel_hom f
  have : FormallyUnramified (Limits.kernel f).X.hom :=
    formallyUnramified_kernel_mulBy B m hm
  have hK : Etale (Limits.kernel f).X.hom := Etale.of_formallyUnramified_of_flat _
  exact (CategoryTheory.Grp.etale_iff_etale_kernel f).mpr hK

/-- Multiplication by `m : ℕ` with `(m : k) ≠ 0` on an abelian variety over `k` is étale
whenever it is an isogeny. -/
theorem etale_mulBy_of_isIsogeny {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (m : ℕ) (hm : (m : k) ≠ 0)
    (hiso : TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny (B.mulBy (m : ℤ))) :
    Etale (B.mulBy (m : ℤ)).hom.hom.hom.hom.left :=
  have : IsFinite (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := hiso.isFinite
  have : Surjective (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := hiso.surjective
  etale_mulBy_of_isFinite_of_surjective B m hm

private lemma degree_eq_of_conj {S : Scheme} {G₁ G₂ : Grp (Over S)} (e : G₁ ≅ G₂)
    (f₁ : G₁ ⟶ G₁) (f₂ : G₂ ⟶ G₂) [Flat f₂.hom.hom.left] [IsFinite f₂.hom.hom.left]
    (w : f₁ ≫ e.hom = e.hom ≫ f₂) (s : S) :
    TauCeti.GroupScheme.degree f₁ s = TauCeti.GroupScheme.degree f₂ s := by
  let kHom : Limits.kernel f₁ ⟶ Limits.kernel f₂ := Limits.kernel.map f₁ f₂ e.hom e.hom w
  let kInv : Limits.kernel f₂ ⟶ Limits.kernel f₁ :=
    Limits.kernel.map f₂ f₁ e.inv e.inv
      (by rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc])
  have : IsIso kHom := ⟨kInv,
    Limits.equalizer.hom_ext (by simp [kHom, kInv]),
    Limits.equalizer.hom_ext (by simp [kHom, kInv])⟩
  have : IsIso kHom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget (Over S) ⋙ Over.forget S).map kHom))
  have : Flat (Limits.kernel f₂).X.hom := TauCeti.GroupScheme.flat_kernel_hom f₂
  have : IsFinite (Limits.kernel f₂).X.hom := TauCeti.GroupScheme.isFinite_kernel_hom f₂
  rw [TauCeti.GroupScheme.degree_apply, TauCeti.GroupScheme.degree_apply,
    ← Over.w kHom.hom.hom, Scheme.Hom.finrank_comp_left_of_isIso]

/-- Base-change descent of `MulByDegree` from `AlgebraicClosure k` to `k`. -/
theorem mulByDegree_of_baseChange_algClosure {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (h : Lib.HilbertModularForms.Geometry.Engine.MulByDegree (AlgebraicClosure k)
      (B.baseChange (AlgebraicClosure k))) :
    Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B := by
  intro m hm
  let L := AlgebraicClosure k
  let B' := B.baseChange L
  have hmL : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact map_ne_zero_iff _ (algebraMap k L).injective |>.mpr hm
  obtain ⟨hfin', het', hdeg'⟩ := h m hmL
  let p : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  let f' : Grp.mk B'.toOver ⟶ Grp.mk B'.toOver := (B'.mulBy (m : ℤ)).hom.hom
  have h_bc : AbelianVariety.Hom.baseChange (B.mulBy (m : ℤ)) L = B'.mulBy (m : ℤ) :=
    AbelianVariety.baseChange_mulBy B L (m : ℤ)
  have hpb := Over.isPullback_pullback_map_left p f.hom.hom
  have hp_surj : Surjective p := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨s'⟩ : Nonempty (Spec (.of L)) := inferInstance
    exact ⟨s', Subsingleton.elim _ _⟩
  have hp_flat : Flat p :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hp_qc : QuasiCompact p := inferInstance
  have hbase_pb : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.fst B.toOver.hom p) :=
    ⟨⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback B.toOver.hom p).flip hp_surj,
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback B.toOver.hom p).flip hp_flat⟩,
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback B.toOver.hom p).flip hp_qc⟩
  have : MorphismProperty.RespectsIso @Etale := Etale.etale_isStableUnderBaseChange.respectsIso
  have hfin_pb : IsFinite ((Over.pullback p).map f.hom.hom).left :=
    (AbelianVariety.baseChange_property_iff (B.mulBy (m : ℤ)) L @IsFinite).mp (h_bc ▸ hfin')
  have het_pb : Etale ((Over.pullback p).map f.hom.hom).left :=
    (AbelianVariety.baseChange_property_iff (B.mulBy (m : ℤ)) L @Etale).mp (h_bc ▸ het')
  have hfin : IsFinite f.hom.hom.left :=
    MorphismProperty.of_isPullback_of_descendsAlong hpb hbase_pb hfin_pb
  have het : Etale f.hom.hom.left :=
    MorphismProperty.of_isPullback_of_descendsAlong hpb hbase_pb het_pb
  have hflat : Flat f.hom.hom.left := inferInstance
  refine ⟨hfin, het, fun s ↦ ?_⟩
  obtain ⟨s'⟩ : Nonempty (Spec (.of L)) := inferInstance
  have hs : s = p s' := Subsingleton.elim _ _
  let eB : Grp.mk B'.toOver ≅ (Over.pullback p).mapGrp.obj (Grp.mk B.toOver) :=
    eqToIso (congrArg (CommGrp.forget₂Grp _).obj
      (AbelianVariety.commGrpMk_baseChange_toOver B L))
  have hw : f' ≫ eB.hom = eB.hom ≫ (Over.pullback p).mapGrp.map f := by
    ext : 1
    have h1 := congrArg AbelianVariety.Hom.toOverHom h_bc
    rw [AbelianVariety.Hom.toOverHom_baseChange] at h1
    have heB : eB.hom.hom.hom = eqToHom (AbelianVariety.baseChange_toOver B L) := by
      change (Grp.forget (Over (Spec (.of L)))).map (eqToHom _) = _
      exact eqToHom_map (Grp.forget (Over (Spec (.of L)))) _
    have h2 : AbelianVariety.Hom.toOverHom (B'.mulBy (m : ℤ)) ≫
        eqToHom (AbelianVariety.baseChange_toOver B L) =
        eqToHom (AbelianVariety.baseChange_toOver B L) ≫
          (Over.pullback p).map (AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ))) := by
      calc _ = (eqToHom (AbelianVariety.baseChange_toOver B L) ≫
              (Over.pullback p).map (AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ))) ≫
              eqToHom (AbelianVariety.baseChange_toOver B L).symm) ≫
            eqToHom (AbelianVariety.baseChange_toOver B L) := by rw [h1]
        _ = _ := by simp [Category.assoc]
    change (B'.mulBy (m : ℤ)).hom.hom.hom.hom ≫ eB.hom.hom.hom =
      eB.hom.hom.hom ≫ ((Over.pullback p).map (AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ))))
    simp only [heB]
    exact h2
  have : Flat ((Over.pullback p).mapGrp.map f).hom.hom.left :=
    MorphismProperty.of_isPullback hpb.flip hflat
  have : IsFinite ((Over.pullback p).mapGrp.map f).hom.hom.left :=
    MorphismProperty.of_isPullback hpb.flip hfin
  have hk_deg : TauCeti.GroupScheme.degree ((Over.pullback p).mapGrp.map f) s' =
      TauCeti.GroupScheme.degree f' s' :=
    (degree_eq_of_conj eB f' ((Over.pullback p).mapGrp.map f) hw s').symm
  have hdim : Module.finrank k B.TangentSpace = Module.finrank L B'.TangentSpace := by
    have h1 : (Module.finrank k B.TangentSpace : WithBot ℕ∞) =
        (Module.finrank L B'.TangentSpace : WithBot ℕ∞) := by
      rw [TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim B,
        TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim B',
        TauCeti.AlgebraicGeometry.AbelianVariety.baseChange_dim,
        TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field B.toOver.hom,
        TauCeti.AlgebraicGeometry.AbelianVariety.dim]
    exact Nat.cast_injective h1
  rw [hs, ← TauCeti.GroupScheme.degree_pullback_mapGrp_map f p s', hk_deg, hdeg' s', hdim]

end Lib.AlgebraicGeometry.AbelianVariety
