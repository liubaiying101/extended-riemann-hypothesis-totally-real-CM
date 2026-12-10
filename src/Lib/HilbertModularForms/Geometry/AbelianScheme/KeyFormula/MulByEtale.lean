module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PicRat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensor
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberAmpleVanishing
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.CategoryTheory.Comma.Over

/-!
# `PicRatEq` Descent and Étaleness of `[m]` on an Abelian Scheme

1. `picRatEq_of_pullback_finiteLocallyFree` / `picRatEq_of_pullback_finiteEtale_connected`:
   `PicRatEq` descends along any finite locally free cover of constant positive rank (in particular
   any connected finite étale cover of a connected base).
2. `isPullback_mulByOver_baseChange`: `[m]` commutes with arbitrary base change `A.baseChange f`.
3. `isFinite_mulByOver`, `surjective_mulByOver`, `flat_mulByOver`, `etale_mulByOver`,
   `finrank_mulByOver`: on any commutative abelian scheme `A / S` with `IsUnit (m : Γ(S, ⊤))`,
   multiplication by `m` is finite, flat, surjective, and étale of rank `m^(2g)`.
4. `torsionFiniteEtale` & `finrank_torsionFiniteEtale`: `A[m]` (the fiber of `[m]` over
   `A.zeroSection`) as a `FiniteEtaleScheme S` of constant rank `m^(2g)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **`PicRatEq` torsion descent**: along a finite flat locally finitely presented morphism
`f : S' ⟶ S` of constant positive rank `R₀ > 0`, `PicRatEq` descends from `S'` to `S`. -/
theorem picRatEq_of_pullback_finiteLocallyFree {S S' : Scheme.{0}} (f : S' ⟶ S)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] {R₀ : ℕ} (hR₀ : 0 < R₀)
    (hrk : ∀ x : S, f.finrank x = R₀) {a b : LineBundleClass S}
    (h : PicRatEq (LineBundleClass.pullback f a) (LineBundleClass.pullback f b)) :
    PicRatEq a b := by
  obtain ⟨M, hM, hpow⟩ := h
  have htriv : LineBundleClass.pullback f ((a * b⁻¹) ^ M) = 1 := by
    rw [LineBundleClass.pullback_pow, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      mul_pow, inv_pow, hpow, mul_inv_cancel]
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective ((a * b⁻¹) ^ M)
  rw [← hL, LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial,
    LineBundleClass.mk_eq_mk_iff] at htriv
  obtain ⟨eL⟩ := htriv
  let E : FiniteLocallyFreeSheaf S :=
    (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf S'))
  have hErk : ∀ x : S, E.rank x = R₀ := fun x ↦
    (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f x).trans (hrk x)
  let Lflf := (InvertibleSheaf.toFiniteLocallyFree S).obj L
  let ePull : ((FiniteLocallyFreeSheaf.pullback f).obj Lflf).obj ≅ 𝟙_ S'.Modules :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f Lflf) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm ≪≫ eL ≪≫
      (SheafOfModules.isInvertible S').ι.mapIso (InvertibleSheaf.trivialIsoTensorUnit S')
  let eE : E.obj ≅ (Scheme.Modules.pushforward f).obj (𝟙_ S'.Modules) :=
    eqToIso (FiniteLocallyFreeSheaf.pushforward_obj_obj f (𝟙_ (FiniteLocallyFreeSheaf S')))
  let eTensor : (E ⊗ Lflf).obj ≅ E.obj :=
    β_ E.obj Lflf.obj ≪≫
      (Iso.refl Lflf.obj ⊗ᵢ eE) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f Lflf ≪≫
      (Scheme.Modules.pushforward f).mapIso ePull ≪≫ eE.symm
  let eFLF : E ⊗ Lflf ≅ E := ObjectProperty.isoMk _ eTensor
  have hdet : LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E ⊗ Lflf)) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det E) := by
    let eDet : FiniteLocallyFreeSheaf.det (E ⊗ Lflf) ≅ FiniteLocallyFreeSheaf.det E :=
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
        (FiniteLocallyFreeSheaf.determinantCore S).mapIso (Core.isoMk eFLF) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S).ι.mapIso eDet⟩
  rw [det_tensor_invertible E L hErk] at hdet
  have hLR : (LineBundleClass.mk L) ^ R₀ = 1 := mul_left_cancel (hdet.trans (mul_one _).symm)
  rw [hL, ← pow_mul, mul_pow, inv_pow, mul_inv_eq_one] at hLR
  exact ⟨M * R₀, Nat.mul_pos hM hR₀, hLR⟩

/-- Over a connected base `S`, `PicRatEq` descends along any connected finite étale cover
`P : FiniteEtaleScheme S`. -/
theorem picRatEq_of_pullback_finiteEtale_connected {S : Scheme.{0}} [ConnectedSpace S]
    (P : FiniteEtaleScheme S) [PreGaloisCategory.IsConnected P] {a b : LineBundleClass S}
    (h : PicRatEq (LineBundleClass.pullback P.obj.hom a) (LineBundleClass.pullback P.obj.hom b)) :
    PicRatEq a b := by
  have : ConnectedSpace P.obj.left := (FiniteEtaleScheme.isConnected_iff_connectedSpace P).mp ‹_›
  obtain ⟨p₀⟩ : Nonempty P.obj.left := inferInstance
  let s₀ : S := P.obj.hom p₀
  let E : FiniteLocallyFreeSheaf S :=
    (FiniteLocallyFreeSheaf.pushforward P.obj.hom).obj (𝟙_ (FiniteLocallyFreeSheaf P.obj.left))
  have hrk : ∀ x : S, P.obj.hom.finrank x = E.rank s₀ := fun x ↦ by
    rw [← FiniteLocallyFreeSheaf.rank_pushforward_unit_apply P.obj.hom x]
    exact E.rank.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ x) (Set.mem_univ s₀)
  have hpos : 0 < E.rank s₀ := by
    rw [← hrk s₀]
    exact lt_of_lt_of_le Nat.zero_lt_one (Scheme.Hom.one_le_finrank_map P.obj.hom p₀)
  exact picRatEq_of_pullback_finiteLocallyFree P.obj.hom hpos hrk h

private lemma mul_eq_fst_mul_snd {S : Scheme.{0}} (A : AbelianScheme S) :
    (μ[A.toOver] : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst A.toOver A.toOver * snd A.toOver A.toOver := by
  rw [Hom.mul_def, lift_fst_snd, Category.id_comp]

private lemma tensorHom_comp_mul {S : Scheme.{0}} (A : AbelianScheme S)
    (u v : A.toOver ⟶ A.toOver) :
    (u ⊗ₘ v) ≫ μ[A.toOver] = (fst A.toOver A.toOver ≫ u) * (snd A.toOver A.toOver ≫ v) := by
  rw [Hom.mul_def]
  exact congrArg (· ≫ μ[A.toOver]) (by apply CartesianMonoidalCategory.hom_ext <;> simp)

/-- `mulByOver A m` is a monoid homomorphism on `A.toOver` when `A` is commutative. -/
instance isMonHom_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (m : ℕ) : IsMonHom (mulByOver A m) := by
  have hmul : ∀ n : ℕ, IsMonHom (mulByOver A n) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change η ≫ (1 : A.toOver ⟶ A.toOver) = η
        exact MonObj.comp_one η
      · change μ ≫ (1 : A.toOver ⟶ A.toOver) = ((1 : A.toOver ⟶ A.toOver) ⊗ₘ 1) ≫ μ
        rw [MonObj.comp_one, tensorHom_comp_mul, MonObj.comp_one, MonObj.comp_one, mul_one]
    | succ n ih =>
      have : IsMonHom (mulByOver A n) := ih
      refine ⟨?_, ?_⟩
      · change η ≫ (mulByOver A n * 𝟙 A.toOver) = η
        rw [MonObj.comp_mul, IsMonHom.one_hom (f := mulByOver A n), Category.comp_id]
        have hη : (η[A.toOver] : 𝟙_ (Over S) ⟶ A.toOver) = 1 := by
          rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
        rw [hη, mul_one]
      · change μ ≫ (mulByOver A n * 𝟙 A.toOver) =
          ((mulByOver A n * 𝟙 A.toOver) ⊗ₘ (mulByOver A n * 𝟙 A.toOver)) ≫ μ
        rw [MonObj.comp_mul, IsMonHom.mul_hom (f := mulByOver A n), Category.comp_id,
          tensorHom_comp_mul, tensorHom_comp_mul, mul_eq_fst_mul_snd A,
          MonObj.comp_mul, MonObj.comp_mul, Category.comp_id, Category.comp_id]
        exact mul_mul_mul_comm _ _ _ _
  exact hmul m

/-- Multiplication by `m` as an endomorphism in `AbelianScheme S`. -/
def mulByAbelianHom {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (m : ℕ) :
    A ⟶ A :=
  AbelianScheme.homMk (mulByOver A m) (IsMonHom.one_hom _) (IsMonHom.mul_hom _)

@[simp]
lemma toOverHom_mulByAbelianHom {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (m : ℕ) : AbelianScheme.toOverHom (mulByAbelianHom A m) = mulByOver A m :=
  AbelianScheme.toOverHom_homMk _ _ _

lemma mulByOver_baseChange_comm {S T : Scheme.{0}} (A : AbelianScheme S) (f : T ⟶ S) (m : ℕ) :
    (mulByOver (A.baseChange f) m).left ≫ pullback.fst A.toOver.hom f =
      pullback.fst A.toOver.hom f ≫ (mulByOver A m).left := by
  let push :=
    TauCeti.GroupScheme.baseChangePointMulEquiv f (Grp.mk A.toOver) (A.baseChange f).toOver
  let idBase : (A.baseChange f).toOver ⟶ ((Over.pullback f).mapGrp.obj (Grp.mk A.toOver)).X :=
    𝟙 (A.baseChange f).toOver
  have h1 : (push (mulByOver (A.baseChange f) m)).left =
      (mulByOver (A.baseChange f) m).left ≫ pullback.fst A.toOver.hom f :=
    TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left f (Grp.mk A.toOver) _ _
  have h2 : push (mulByOver (A.baseChange f) m) = (push idBase) ^ m :=
    map_pow push idBase m
  have h3 : (push idBase) ^ m = push idBase ≫ mulByOver A m := by
    let ψ : (A.toOver ⟶ A.toOver) →* ((Over.map f).obj (A.baseChange f).toOver ⟶ A.toOver) :=
      { toFun := fun u ↦ push idBase ≫ u
        map_one' := MonObj.comp_one _
        map_mul' := fun u v ↦ MonObj.comp_mul _ u v }
    have hid : ψ (𝟙 A.toOver) = push idBase := by dsimp [ψ]; exact Category.comp_id _
    rw [← hid, ← ψ.map_pow]; rfl
  have h4 : (push idBase).left = pullback.fst A.toOver.hom f := by
    rw [TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left]
    exact Category.id_comp _
  rw [← h1, h2, h3, Over.comp_left, h4]
  rfl

/-- Base change square for `mulByOver`: `[m]` on `A.baseChange f` pulls back `[m]` on `A`. -/
lemma isPullback_mulByOver_baseChange {S T : Scheme.{0}} (A : AbelianScheme S) (f : T ⟶ S) (m : ℕ) :
    IsPullback (pullback.fst A.toOver.hom f) (mulByOver (A.baseChange f) m).left
      (mulByOver A m).left (pullback.fst A.toOver.hom f) := by
  have heq : (mulByOver (A.baseChange f) m).left = ((Over.pullback f).map (mulByOver A m)).left := by
    refine pullback.hom_ext ?_ ?_
    · exact (mulByOver_baseChange_comm A f m).trans
        (Over.isPullback_pullback_map_left f (mulByOver A m)).w.symm
    · exact (Over.w (mulByOver (A.baseChange f) m)).trans
        (Over.w ((Over.pullback f).map (mulByOver A m))).symm
  rw [heq]
  exact (Over.isPullback_pullback_map_left f (mulByOver A m)).flip

private lemma natCast_ne_zero_of_isUnit_global {S : Scheme.{0}} {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) {K : Type} [Field K] (f : Spec (.of K) ⟶ S) :
    (m : K) ≠ 0 := by
  let φ : Γ(S, ⊤) →+* K := (Scheme.ΓSpecIso (.of K)).hom.hom.comp f.appTop.hom
  have hu : IsUnit (m : K) := by
    have := hm.map φ
    simpa only [map_natCast] using this
  exact hu.ne_zero

/-- Multiplication by `m` is finite whenever `IsUnit (m : Γ(S, ⊤))`. -/
theorem isFinite_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) : IsFinite (mulByOver A m).left := by
  have hcomp_prop : IsProper ((mulByOver A m).left ≫ A.toOver.hom) := by
    rw [Over.w (mulByOver A m)]; infer_instance
  have hprop : IsProper (mulByOver A m).left :=
    IsProper.of_comp (mulByOver A m).left A.toOver.hom
  have hq : LocallyQuasiFinite (mulByOver A m).left := by
    refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y ↦ ?_
    let s : S := A.toOver.hom y
    let t := S.fromSpecResidueField s
    let As := A.baseChange t
    have hmK : (m : S.residueField s) ≠ 0 := natCast_ne_zero_of_isUnit_global hm t
    have : IsFinite (mulByOver As m).left := (mulByOver_finite_etale_rank As hmK).1
    have hpb_A : IsPullback (pullback.fst A.toOver.hom t) As.toOver.hom A.toOver.hom t :=
      IsPullback.of_hasPullback A.toOver.hom t
    obtain ⟨ys, hys, -⟩ := Scheme.exists_preimage_of_isPullback hpb_A y
      (IsLocalRing.closedPoint (S.residueField s)) (S.fromSpecResidueField_apply s _).symm
    have hpb_m := isPullback_mulByOver_baseChange A t m
    have hfib : ((mulByOver As m).left ⁻¹' {ys}).Finite :=
      (mulByOver As m).left.finite_preimage_singleton ys
    refine (hfib.image (pullback.fst A.toOver.hom t)).subset fun x hx ↦ ?_
    obtain ⟨p, hpx, hpy⟩ := Scheme.exists_preimage_of_isPullback hpb_m x ys
      ((Set.mem_singleton_iff.mp hx).trans hys.symm)
    exact ⟨p, hpy, hpx⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite (mulByOver A m).left

/-- Multiplication by `m` is surjective whenever `IsUnit (m : Γ(S, ⊤))`. -/
theorem surjective_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) : Surjective (mulByOver A m).left := by
  refine ⟨fun y ↦ ?_⟩
  let s : S := A.toOver.hom y
  let t := S.fromSpecResidueField s
  let As := A.baseChange t
  have hmK : (m : S.residueField s) ≠ 0 := natCast_ne_zero_of_isUnit_global hm t
  obtain ⟨hfin_s, _, hfl_s, hlfp_s, _, _, _, hrk_s⟩ := mulByOver_finite_etale_rank As hmK
  have : IsFinite (mulByOver As m).left := hfin_s
  have : Flat (mulByOver As m).left := hfl_s
  have : LocallyOfFinitePresentation (mulByOver As m).left := hlfp_s
  have hpb_A := IsPullback.of_hasPullback A.toOver.hom t
  obtain ⟨ys, hys, -⟩ := Scheme.exists_preimage_of_isPullback hpb_A y
    (IsLocalRing.closedPoint (S.residueField s)) (S.fromSpecResidueField_apply s _).symm
  have hsurj_s : Surjective (mulByOver As m).left := by
    refine (Scheme.Hom.one_le_finrank_iff_surjective (mulByOver As m).left).mp fun z ↦ ?_
    have hrk : (mulByOver As m).left.finrank z =
        m ^ (2 * Module.finrank (IsLocalRing.ResidueField (S.presheaf.stalk s))
          As.toAbelianVariety.TangentSpace) :=
      (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply (mulByOver As m).left z).symm.trans
        (hrk_s z)
    change 1 ≤ (mulByOver As m).left.finrank z
    rw [hrk]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by rintro rfl; exact hmK Nat.cast_zero))
  obtain ⟨xs, hxs⟩ := hsurj_s.1 ys
  refine ⟨pullback.fst A.toOver.hom t xs, ?_⟩
  have hcomm := congrArg (fun g : As.toScheme ⟶ A.toScheme ↦ g xs)
    (mulByOver_baseChange_comm A t m)
  exact hcomm.symm.trans (by
    change pullback.fst A.toOver.hom t ((mulByOver As m).left xs) = y
    rw [hxs, hys])

/-- Multiplication by `m` is flat whenever `IsUnit (m : Γ(S, ⊤))` and `A` is commutative. -/
theorem flat_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver] {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) : Flat (mulByOver A m).left := by
  have hfin : IsFinite (AbelianScheme.toOverHom (mulByAbelianHom A m)).left := by
    rw [toOverHom_mulByAbelianHom]; exact isFinite_mulByOver A hm
  have hsurj : Surjective (AbelianScheme.toOverHom (mulByAbelianHom A m)).left := by
    rw [toOverHom_mulByAbelianHom]; exact surjective_mulByOver A hm
  have hisog : AbelianScheme.IsIsogeny (mulByAbelianHom A m) :=
    (AbelianScheme.isIsogeny_iff_isFinite_and_surjective (mulByAbelianHom A m)).mpr ⟨hfin, hsurj⟩
  have hfl := AbelianScheme.IsIsogeny.flat hisog
  rwa [toOverHom_mulByAbelianHom] at hfl

/-- Multiplication by `m` is étale whenever `IsUnit (m : Γ(S, ⊤))` and `A` is commutative. -/
theorem etale_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver] {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) : Etale (mulByOver A m).left := by
  have : IsFinite (mulByOver A m).left := isFinite_mulByOver A hm
  have : Flat (mulByOver A m).left := flat_mulByOver A hm
  have : LocallyOfFinitePresentation (mulByOver A m).left := by
    have hlfp : LocallyOfFinitePresentation
        (AbelianScheme.toOverHom (mulByAbelianHom A m)).left := inferInstance
    rwa [toOverHom_mulByAbelianHom] at hlfp
  have hfu : FormallyUnramified (mulByOver A m).left := by
    refine (mulByOver A m).left.formallyUnramified_of_formallyUnramified_baseChange_field
      fun K _ g ↦ ?_
    let t : Spec (.of K) ⟶ S := g ≫ A.toOver.hom
    let Ak := A.baseChange t
    have hmK : (m : K) ≠ 0 := natCast_ne_zero_of_isUnit_global hm t
    have : Etale (mulByOver Ak m).left := (mulByOver_finite_etale_rank Ak hmK).2.1
    let g' : Spec (.of K) ⟶ Ak.toScheme := pullback.lift g (𝟙 _) (by simp [t])
    have hg' : g' ≫ pullback.fst A.toOver.hom t = g := pullback.lift_fst _ _ _
    have hpb_m := isPullback_mulByOver_baseChange A t m
    have hpb_tot : IsPullback (pullback.fst (mulByOver Ak m).left g' ≫ pullback.fst A.toOver.hom t)
        (pullback.snd (mulByOver Ak m).left g') (mulByOver A m).left g := by
      rw [← hg']
      exact (IsPullback.of_hasPullback (mulByOver Ak m).left g').paste_horiz hpb_m
    have : FormallyUnramified (pullback.snd (mulByOver Ak m).left g') := inferInstance
    have : FormallyUnramified (hpb_tot.isoPullback.inv ≫ pullback.snd (mulByOver Ak m).left g') :=
      inferInstance
    rwa [hpb_tot.isoPullback_inv_snd] at this
  exact Etale.of_formallyUnramified_of_flat (mulByOver A m).left

/-- Multiplication by `m` has constant rank `m^(2g)` when `A / S` has relative dimension `g`
and `IsUnit (m : Γ(S, ⊤))`. -/
theorem finrank_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g m : ℕ} [SmoothOfRelativeDimension g A.toOver.hom] (hm : IsUnit (m : Γ(S, ⊤)))
    (y : A.toScheme) : (mulByOver A m).left.finrank y = m ^ (2 * g) := by
  have : IsFinite (mulByOver A m).left := isFinite_mulByOver A hm
  have : Flat (mulByOver A m).left := flat_mulByOver A hm
  let s : S := A.toOver.hom y
  let t := S.fromSpecResidueField s
  let As := A.baseChange t
  have hmK : (m : S.residueField s) ≠ 0 := natCast_ne_zero_of_isUnit_global hm t
  let K := IsLocalRing.ResidueField (S.presheaf.stalk s)
  have hsm_g : SmoothOfRelativeDimension g As.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom t))
  have hsm_tg : SmoothOfRelativeDimension
      (Module.finrank K As.toAbelianVariety.TangentSpace) As.toOver.hom :=
    AbelianVariety.smoothOfRelativeDimension_finrank_tangentSpace As.toAbelianVariety
  have hdim : Module.finrank K As.toAbelianVariety.TangentSpace = g := by
    have h1 := (AbelianScheme.smoothOfRelativeDimension_iff As g).mp hsm_g
      (IsLocalRing.closedPoint K)
    have h2 := (AbelianScheme.smoothOfRelativeDimension_iff As _).mp hsm_tg
      (IsLocalRing.closedPoint K)
    exact h2.symm.trans h1
  obtain ⟨hfin_s, _, hfl_s, hlfp_s, _, _, _, hrk_s⟩ := mulByOver_finite_etale_rank As hmK
  have : IsFinite (mulByOver As m).left := hfin_s
  have : Flat (mulByOver As m).left := hfl_s
  have : LocallyOfFinitePresentation (mulByOver As m).left := hlfp_s
  have hpb_A := IsPullback.of_hasPullback A.toOver.hom t
  obtain ⟨ys, hys, -⟩ := Scheme.exists_preimage_of_isPullback hpb_A y
    (IsLocalRing.closedPoint K) (S.fromSpecResidueField_apply s _).symm
  have hpb_m := isPullback_mulByOver_baseChange A t m
  have hfr : (mulByOver As m).left.finrank ys = (mulByOver A m).left.finrank y := by
    have h := Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb_m ys
    exact h.trans (congrArg (mulByOver A m).left.finrank hys)
  rw [← hfr]
  exact (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply (mulByOver As m).left ys).symm.trans
    ((hrk_s ys).trans (congrArg (fun d ↦ m ^ (2 * d)) hdim))

/-- The `m`-torsion subscheme `A[m]` (pullback of `[m]` along `A.zeroSection`) as a
`FiniteEtaleScheme S` whenever `IsUnit (m : Γ(S, ⊤))`. -/
def torsionFiniteEtale {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver] {m : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) : FiniteEtaleScheme S :=
  have : IsFinite (mulByOver A m).left := isFinite_mulByOver A hm
  have : Etale (mulByOver A m).left := etale_mulByOver A hm
  FiniteEtaleScheme.ofHom (pullback.snd (mulByOver A m).left A.zeroSection)

/-- The `m`-torsion `FiniteEtaleScheme S` has constant rank `m^(2g)` at every point of `S`. -/
theorem finrank_torsionFiniteEtale {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g m : ℕ} [SmoothOfRelativeDimension g A.toOver.hom] (hm : IsUnit (m : Γ(S, ⊤))) (s : S) :
    (torsionFiniteEtale A hm).obj.hom.finrank s = m ^ (2 * g) := by
  have : IsFinite (mulByOver A m).left := isFinite_mulByOver A hm
  have : Flat (mulByOver A m).left := flat_mulByOver A hm
  unfold torsionFiniteEtale
  rw [FiniteEtaleScheme.ofHom_obj]
  change (pullback.snd (mulByOver A m).left A.zeroSection).finrank s = m ^ (2 * g)
  rw [Scheme.Hom.finrank_pullback_snd]
  exact finrank_mulByOver A hm (A.zeroSection s)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
