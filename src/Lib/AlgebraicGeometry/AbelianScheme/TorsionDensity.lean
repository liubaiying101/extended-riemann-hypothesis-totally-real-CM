module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Zariski density of prime-power torsion on abelian varieties over algebraically closed fields

Provides `HasMulByDegree` (matching `MulByDegree` in `Interfaces.lean`) and proves
`dense_primePowerTorsion_algClosed`: for any abelian variety `B` over an algebraically closed field
`k` and any prime `ℓ` with `(ℓ : k) ≠ 0`, assuming `HasMulByDegree k` on abelian varieties over `k`,
the `ℓ^∞`-torsion `k`-points are Zariski-dense in `B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Over TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.MonObj AbelianVariety.Hom

namespace Lib.AlgebraicGeometry.AbelianScheme

/-- Degree formula for multiplication by `m` away from residue characteristic on an abelian
variety over a field `k` (matching `MulByDegree` in `Interfaces.lean`). -/
def HasMulByDegree (k : Type) [Field k] (B : AbelianVariety k) : Prop :=
  ∀ m : ℕ, (m : k) ≠ 0 →
    let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
    IsFinite f.hom.hom.left ∧ Etale f.hom.hom.left ∧
      ∀ s, TauCeti.GroupScheme.degree f s = m ^ (2 * Module.finrank k B.TangentSpace)

private lemma mulBy_eq_commGrpCast {k : Type} [Field k] (A : AbelianVariety k) (m : ℕ) :
    (A.mulBy (m : ℤ)).hom.hom =
      (CommGrp.forget₂Grp _).map (m : CategoryTheory.End (CommGrp.mk A.toOver)).asHom := by
  have h (n : ℕ) : AbelianVariety.Hom.toOverHom (A.mulBy (n : ℤ)) = 𝟙 A.toOver ^ n := by
    induction n with
    | zero => simp [AbelianVariety.mulBy_zero]
    | succ n ih =>
      rw [Nat.cast_succ, AbelianVariety.mulBy_add, AbelianVariety.mulBy_one, pow_succ]
      exact congrArg (· * 𝟙 A.toOver) ih
  ext1; ext1
  exact congrArg Over.Hom.left (((h m).trans (zpow_natCast _ m).symm).trans
    (CommGrp.intCast_hom_hom_hom (CommGrp.mk A.toOver) (m : ℤ)).symm)

private lemma comp_pow_over {S : Scheme.{0}} {A T T' : Over S} [MonObj A]
    (g : T' ⟶ T) (p : T ⟶ A) : ∀ k : ℕ, (g ≫ p) ^ k = g ≫ p ^ k
  | 0 => (MonObj.comp_one g).symm
  | k + 1 => by rw [pow_succ, pow_succ, MonObj.comp_mul, comp_pow_over g p k]

private lemma pow_eq_comp_id_pow {S : Scheme.{0}} {A T : Over S} [MonObj A]
    (p : T ⟶ A) : ∀ k : ℕ, p ^ k = p ≫ 𝟙 A ^ k
  | 0 => (MonObj.comp_one p).symm
  | k + 1 => by rw [pow_succ, pow_succ, MonObj.comp_mul, Category.comp_id, pow_eq_comp_id_pow p k]

private noncomputable def s0Iso (k : Type) [Field k] :
    Over.mk (𝟙 (Spec (.of k))) ≅ 𝟙_ (Over (Spec (.of k))) :=
  Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom])

private lemma point_comp_toUnit_inv {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    (z c : Over.mk (𝟙 (Spec (.of k))) ⟶ G) : z ≫ toUnit G ≫ (s0Iso k).inv ≫ c = c := by
  rw [← Category.assoc, ← Category.assoc, Subsingleton.elim (z ≫ toUnit G) (s0Iso k).hom,
    (s0Iso k).hom_inv_id, Category.id_comp]

private lemma mulBy_torsion_natCard_eq {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    (m : ℕ) (hm : (m : k) ≠ 0) (hdeg : HasMulByDegree k A) :
    Nat.card { x : Over.mk (𝟙 (Spec (.of k))) ⟶ A.toOver // x ^ m = 1 } =
      m ^ (2 * Module.finrank k A.TangentSpace) := by
  let f : Grp.mk A.toOver ⟶ Grp.mk A.toOver := (A.mulBy (m : ℤ)).hom.hom
  obtain ⟨hf_fin, hf_et, hf_deg⟩ := hdeg m hm
  have : Etale f.hom.hom.left := hf_et; have : Etale (kernel f).X.hom := Grp.etale_kernel_hom f hf_et
  have : IsFinite (kernel f).X.hom := MorphismProperty.of_isPullback (by
    simpa only [Over.forget_map, Over.toUnit_left] using (isPullback_kernel_hom f).map (Over.forget _)) hf_fin
  have hcard := (kernel f).X.hom.natCard_eq_finrank_of_etale (default : Spec (.of k))
  rw [← degree_apply f default, hf_deg default] at hcard
  have hf_pow : f.hom.hom = 𝟙 A.toOver ^ m := by
    dsimp only [f]; rw [mulBy_eq_commGrpCast A m, CommGrp.forget₂Grp_map_hom]
    exact (CommGrp.intCast_hom_hom_hom (CommGrp.mk A.toOver) (m : ℤ)).trans (zpow_natCast _ _)
  let e1 := s0Iso k
  have hk : (kernel.ι f).hom.hom ≫ f.hom.hom = 1 := congrArg (fun h ↦ h.hom.hom) (kernel.condition f)
  have hx' (x : Over.mk (𝟙 (Spec (.of k))) ⟶ A.toOver) (hx : x ^ m = 1) :
      (e1.inv ≫ x) ≫ f.hom.hom = toUnit _ ≫ η[A.toOver] := by
    rw [hf_pow, ← pow_eq_comp_id_pow, comp_pow_over, hx, MonObj.comp_one]; rfl
  let e_pts : (𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (kernel f).X.hom) ≃
      { x : Over.mk (𝟙 (Spec (.of k))) ⟶ A.toOver // x ^ m = 1 } :=
    { toFun := fun y ↦ ⟨e1.hom ≫ (Over.homMk y.left y.w : 𝟙_ _ ⟶ (kernel f).X) ≫ (kernel.ι f).hom.hom, by
        rw [pow_eq_comp_id_pow, Category.assoc, Category.assoc, ← hf_pow, hk, MonObj.comp_one, MonObj.comp_one]⟩
      invFun := fun ⟨x, hx⟩ ↦ Over.homMk ((isPullback_kernel_hom f).lift (e1.inv ≫ x) (toUnit _) (hx' x hx)).left (by simp)
      left_inv := fun y ↦ OverMorphism.ext (congrArg Over.Hom.left ((isPullback_kernel_hom f).hom_ext
        (by simp [← Category.assoc, e1.inv_hom_id_assoc]) (by simp)).symm)
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (OverMorphism.ext (by
        dsimp only
        have hl : ((isPullback_kernel_hom f).lift (e1.inv ≫ x) (toUnit _) (hx' x hx)).left ≫
            (kernel.ι f).hom.hom.left = (e1.inv ≫ x).left :=
          congrArg Over.Hom.left ((isPullback_kernel_hom f).lift_fst _ _ _)
        change e1.hom.left ≫ ((isPullback_kernel_hom f).lift (e1.inv ≫ x) (toUnit _) (hx' x hx)).left ≫
            (kernel.ι f).hom.hom.left = x.left
        rw [hl, Over.comp_left, ← Category.assoc, ← Over.comp_left, e1.hom_inv_id, Over.id_left, Category.id_comp])) }
  exact (Nat.card_congr e_pts).symm.trans hcard

private lemma pow_comp_isMonHom {S : Scheme.{0}} {H G T : Over S} [MonObj H] [MonObj G]
    (φ : H ⟶ G) [IsMonHom φ] (p : T ⟶ H) (n : ℕ) : (p ^ n) ≫ φ = (p ≫ φ) ^ n := by
  induction n with
  | zero => change (toUnit T ≫ η[H]) ≫ φ = toUnit T ≫ η[G]; rw [Category.assoc, IsMonHom.one_hom]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change (lift (p ^ m) p ≫ μ[H]) ≫ φ = lift ((p ≫ φ) ^ m) (p ≫ φ) ≫ μ[G]
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, CartesianMonoidalCategory.lift_map, ih]

private lemma finite_connectedComponents_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [NoetherianSpace X] : Finite (ConnectedComponents X) := by
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  refine Finite.of_surjective (fun C : irreducibleComponents X ↦ ConnectedComponents.mk C.2.1.nonempty.some)
    fun c ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨C, hC, hxC⟩ := ((sUnion_irreducibleComponents (X := X)).symm ▸ Set.mem_univ x :
    x ∈ ⋃₀ irreducibleComponents X)
  exact ⟨⟨C, hC⟩, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq
    ((IsPreconnected.subset_connectedComponent (fun _ _ hu hv _ ↦ hC.1.2 _ _ hu hv)
      hC.1.nonempty.some_mem) hxC))⟩

private lemma exists_grpObj_closure_torsion {k : Type} [Field k] [IsAlgClosed k]
    (B : AbelianVariety k) (ℓ : ℕ) :
    let S0 : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
    let pt0 : Spec (.of k) := IsLocalRing.closedPoint k
    let S : Set B.toScheme := { pt | ∃ (n : ℕ) (x : S0 ⟶ B.toOver), x ^ (ℓ ^ n) = 1 ∧ x.left pt0 = pt }
    let D := Scheme.IdealSheafData.vanishingIdeal ⟨closure S, isClosed_closure⟩
    let Z_sch : Over (Spec (.of k)) := Over.mk (D.subschemeι ≫ B.toOver.hom)
    ∃ grpZ : GrpObj Z_sch, letI := grpZ
      IsMonHom (Over.homMk D.subschemeι : Z_sch ⟶ B.toOver) ∧ IsCommMonObj Z_sch := by
  intro S0 pt0 S D Z_sch
  let e1 := s0Iso k
  have : AlgebraicGeometry.IsReduced S0.left := inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
  have : AlgebraicGeometry.IsReduced (𝟙_ (Over (Spec (.of k)))).left := isReduced_of_isOpenImmersion e1.inv.left
  have : Subsingleton S0.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let Z : Set B.toScheme := closure S; have hZ_closed : IsClosed Z := isClosed_closure
  let i : Z_sch ⟶ B.toOver := Over.homMk D.subschemeι
  have hZ_range : Set.range D.subschemeι = Z :=
    D.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨Z, hZ_closed⟩)
  have h_one_Z : Set.range η[B.toOver].left ⊆ Z := by
    rintro _ ⟨a, rfl⟩
    rw [show a = e1.hom.left pt0 by rw [← Subsingleton.elim (e1.inv.left a) pt0, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, e1.inv_hom_id]; rfl, ← Scheme.Hom.comp_apply, ← Over.comp_left]
    exact subset_closure ⟨0, 1, by simp, rfl⟩
  have h_inv_Z : Set.range (D.subschemeι ≫ ι[B.toOver].left) ⊆ Z := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Hom.comp_apply]
    have h_img_S : ι[B.toOver].left '' S ⊆ S := by
      rintro _ ⟨_, ⟨n, x, hx, rfl⟩, rfl⟩; exact ⟨n, x⁻¹, by rw [inv_pow, hx, inv_one], rfl⟩
    exact closure_minimal (h_img_S.trans subset_closure) hZ_closed (image_closure_subset_closure_image
      ι[B.toOver].left.continuous ⟨D.subschemeι z, (by rw [← hZ_range]; exact ⟨z, rfl⟩ : D.subschemeι z ∈ Z), rfl⟩)
  have h_pt_mul_Z : ∀ (a b : S0 ⟶ B.toOver), a.left pt0 ∈ Z → b.left pt0 ∈ Z → (a * b).left pt0 ∈ Z := by
    intro a b ha hb
    have h_mul_l (y x : S0 ⟶ B.toOver) : y ≫ lift (toUnit B.toOver ≫ e1.inv ≫ x) (𝟙 B.toOver) ≫ μ[B.toOver] = x * y := by
      rw [← Category.assoc, comp_lift, Category.comp_id, point_comp_toUnit_inv]; rfl
    have h_trans_S (x : S0 ⟶ B.toOver) (hx : ∃ n, x ^ (ℓ ^ n) = 1) :
        (lift (toUnit B.toOver ≫ e1.inv ≫ x) (𝟙 B.toOver) ≫ μ[B.toOver]).left '' Z ⊆ Z := by
      refine (image_closure_subset_closure_image (lift (toUnit B.toOver ≫ e1.inv ≫ x) (𝟙 B.toOver) ≫
        μ[B.toOver]).left.continuous).trans (closure_minimal ?_ hZ_closed)
      rintro _ ⟨_, ⟨m, y, hy, rfl⟩, rfl⟩; obtain ⟨n, hn⟩ := hx
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h_mul_l y x]
      exact subset_closure ⟨n + m, x * y, by rw [mul_pow, pow_add, pow_mul, hn, one_pow, one_mul,
        mul_comm (ℓ ^ n) (ℓ ^ m), pow_mul, hy, one_pow], rfl⟩
    let r_b := lift (𝟙 B.toOver) (toUnit B.toOver ≫ e1.inv ≫ b) ≫ μ[B.toOver]
    have h_r_S : r_b.left '' S ⊆ Z := by
      rintro _ ⟨_, ⟨n, x, hx, rfl⟩, rfl⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left,
        show x ≫ r_b = x * b by rw [← Category.assoc, comp_lift, Category.comp_id, point_comp_toUnit_inv]; rfl, ← h_mul_l b x]
      exact h_trans_S x ⟨n, hx⟩ ⟨b.left pt0, hb, rfl⟩
    rw [← show a ≫ r_b = a * b by rw [← Category.assoc, comp_lift, Category.comp_id, point_comp_toUnit_inv]; rfl,
      Over.comp_left, Scheme.Hom.comp_apply]
    exact (image_closure_subset_closure_image r_b.left.continuous |>.trans (closure_minimal h_r_S hZ_closed)) ⟨a.left pt0, ha, rfl⟩
  let mulZ := Limits.pullback.map Z_sch.hom Z_sch.hom B.toOver.hom B.toOver.hom
    D.subschemeι D.subschemeι (𝟙 _) (by simp [Z_sch]) (by simp [Z_sch]) ≫ μ[B.toOver].left
  have h_mul_Z : Set.range mulZ ⊆ Z := by
    let W := Limits.pullback Z_sch.hom Z_sch.hom; let pW := pullback.fst Z_sch.hom Z_sch.hom ≫ Z_sch.hom
    have : LocallyOfFiniteType Z_sch.hom := by dsimp [Z_sch]; infer_instance
    have : LocallyOfFiniteType pW := by dsimp [pW, W]; infer_instance
    have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace pW
    rw [← Set.image_univ, Set.image_subset_iff, ← closure_closedPoints (X := W)]
    refine closure_minimal (fun w hw ↦ ?_) (hZ_closed.preimage mulZ.continuous)
    obtain ⟨⟨p, hp⟩, hpw⟩ := (pointEquivClosedPoint pW).surjective ⟨w, hw⟩
    let pt_Z : S0 ⟶ Z_sch ⊗ Z_sch := Over.homMk p (by simpa [pW, Z_sch, S0] using hp)
    let a := pt_Z ≫ fst Z_sch Z_sch ≫ i; let b := pt_Z ≫ snd Z_sch Z_sch ≫ i
    have h_comp_mul : pt_Z ≫ (i ⊗ₘ i) ≫ μ[B.toOver] = a * b := by
      rw [← Category.assoc pt_Z (i ⊗ₘ i) μ[B.toOver]]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp [a]) (by simp [b])
    have hw_eq : w = p pt0 := (congrArg Subtype.val hpw).symm
    have h_eq_w : mulZ w = (a * b).left pt0 := by
      rw [hw_eq, ← Scheme.Hom.comp_apply]; exact congrArg (fun (h : S0 ⟶ B.toOver) ↦ h.left pt0) h_comp_mul
    change mulZ w ∈ Z; rw [h_eq_w]
    exact h_pt_mul_Z a b (hZ_range ▸ ⟨(p ≫ pullback.fst _ _) pt0, rfl⟩) (hZ_range ▸ ⟨(p ≫ pullback.snd _ _) pt0, rfl⟩)
  obtain ⟨grpZ, hmonZ⟩ := (exists_grpObj_isMonHom_iff_le (G := B.toOver) D).mpr
    ⟨Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ h_one_Z,
     Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ h_mul_Z,
     Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ h_inv_Z⟩
  let : GrpObj Z_sch := grpZ; have : IsMonHom i := hmonZ; have : Mono i := Over.mono_of_mono_left i
  exact ⟨grpZ, hmonZ, ⟨by
    rw [← cancel_mono i, Category.assoc, IsMonHom.mul_hom i, ← Category.assoc,
      show (β_ Z_sch Z_sch).hom ≫ (i ⊗ₘ i) = (i ⊗ₘ i) ≫ (β_ B.toOver B.toOver).hom from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc, IsCommMonObj.mul_comm, ← IsMonHom.mul_hom i]⟩⟩

private lemma exists_grpObj_identityComponent {k : Type} [Field k] [IsAlgClosed k]
    (Z_sch : Over (Spec (.of k))) [GrpObj Z_sch] [IsReduced Z_sch.left]
    [LocallyOfFiniteType Z_sch.hom] [IsLocallyNoetherian Z_sch.left] :
    let e1 := s0Iso k
    let Z₀ := Z_sch.left.connectedComponentOpen (η[Z_sch].left (e1.hom.left (IsLocalRing.closedPoint k)))
    let Z₀_over : Over (Spec (.of k)) := Over.mk (Z₀.ι ≫ Z_sch.hom)
    ∃ grpZ₀ : GrpObj Z₀_over, letI := grpZ₀
      IsMonHom (Over.homMk Z₀.ι rfl : Z₀_over ⟶ Z_sch) ∧
        GeometricallyIntegral Z₀_over.hom ∧ IsClosedImmersion Z₀.ι := by
  intro e1 Z₀ Z₀_over
  let pt0 : (Over.mk (𝟙 (Spec (.of k)))).left := IsLocalRing.closedPoint k
  have : Subsingleton (Over.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : AlgebraicGeometry.IsReduced (Over.mk (𝟙 (Spec (.of k)))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
  have : AlgebraicGeometry.IsReduced (𝟙_ (Over (Spec (.of k)))).left := isReduced_of_isOpenImmersion e1.inv.left
  have : Smooth Z_sch.hom := smooth_of_isReduced (Grp.mk Z_sch)
  have : Smooth Z₀_over.hom := by dsimp [Z₀_over]; infer_instance
  have : IsClosedImmersion Z₀.ι := Scheme.isClosedImmersion_connectedComponentOpen_ι Z_sch.left (η[Z_sch].left (e1.hom.left pt0))
  have : ConnectedSpace Z₀.toScheme := Scheme.connectedSpace_connectedComponentOpen Z_sch.left (η[Z_sch].left (e1.hom.left pt0))
  have : ConnectedSpace Z₀_over.left := this
  have hη_mem : Set.range η[Z_sch].left ⊆ Set.range Z₀.ι := by
    rintro _ ⟨a, rfl⟩
    rw [show a = e1.hom.left pt0 by rw [← Subsingleton.elim (e1.inv.left a) pt0, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, e1.inv_hom_id]; rfl, Scheme.Opens.range_ι]
    dsimp only [Z₀]; rw [Scheme.coe_connectedComponentOpen]; exact mem_connectedComponent
  let η₀ : 𝟙_ (Over (Spec (.of k))) ⟶ Z₀_over :=
    Over.homMk (IsOpenImmersion.lift Z₀.ι η[Z_sch].left hη_mem) (by
      dsimp [Z₀_over]; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact η[Z_sch].w)
  have hη₀_sec : (e1.hom ≫ η₀).left ≫ Z₀_over.hom = 𝟙 (Spec (.of k)) := by simpa [Over.tensorUnit_hom] using (e1.hom ≫ η₀).w
  have hgi : GeometricallyIntegral Z₀_over.hom := Smooth.geometricallyIntegral_of_section hη₀_sec
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsIntegral Z₀_over.left := GeometricallyIntegral.isIntegral_of_subsingleton (f := Z₀_over.hom)
  have : IsLocallyNoetherian (Spec (.of k)) := inferInstance; have : IsLocallyNoetherian Z₀_over.left := LocallyOfFiniteType.isLocallyNoetherian Z₀_over.hom
  have : IsIntegral (Limits.pullback (C := Scheme) Z₀_over.hom Z₀_over.hom) := inferInstance
  have : ConnectedSpace (Z₀_over ⊗ Z₀_over).left := inferInstanceAs (ConnectedSpace (Limits.pullback (C := Scheme) Z₀_over.hom Z₀_over.hom))
  let j₀ : Z₀_over ⟶ Z_sch := Over.homMk Z₀.ι rfl
  have hη₀ : η₀ ≫ j₀ = η[Z_sch] := OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hη1 : η[Z_sch] = (1 : 𝟙_ _ ⟶ Z_sch) := by
    change _ = toUnit (𝟙_ _) ≫ η[Z_sch]; rw [Subsingleton.elim (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
  have hι_mem : Set.range (Z₀.ι ≫ ι[Z_sch].left) ⊆ Set.range Z₀.ι := by
    rw [Scheme.Opens.range_ι, ← Set.image_univ]; dsimp only [Z₀]; rw [Scheme.coe_connectedComponentOpen]
    have h_inc : (Z₀.ι ≫ ι[Z_sch].left) (η₀.left (e1.hom.left pt0)) = η[Z_sch].left (e1.hom.left pt0) := by
      change (η₀ ≫ j₀ ≫ ι[Z_sch]).left (e1.hom.left pt0) = _
      rw [← Category.assoc, hη₀, hη1, show (1 : 𝟙_ _ ⟶ Z_sch) ≫ ι[Z_sch] = (1 : 𝟙_ _ ⟶ Z_sch)⁻¹ from rfl, inv_one]
    exact IsPreconnected.subset_connectedComponent ((isPreconnected_univ (α := Z₀.toScheme)).image _
      (Z₀.ι ≫ ι[Z_sch].left).continuous.continuousOn) ⟨η₀.left (e1.hom.left pt0), Set.mem_univ _, h_inc⟩
  have hμ_mem : Set.range ((j₀ ⊗ₘ j₀) ≫ μ[Z_sch]).left ⊆ Set.range Z₀.ι := by
    rw [Scheme.Opens.range_ι, ← Set.image_univ]; dsimp only [Z₀]; rw [Scheme.coe_connectedComponentOpen]
    let pt_00 := (lift η₀ η₀).left (e1.hom.left pt0)
    have h_inc : ((j₀ ⊗ₘ j₀) ≫ μ[Z_sch]).left pt_00 = η[Z_sch].left (e1.hom.left pt0) := by
      have h_eq : lift η₀ η₀ ≫ (j₀ ⊗ₘ j₀) ≫ μ[Z_sch] = η[Z_sch] := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_map, hη₀]; change η[Z_sch] * η[Z_sch] = _; rw [hη1, mul_one]
      exact congrArg (fun (h : 𝟙_ _ ⟶ Z_sch) ↦ h.left (e1.hom.left pt0)) h_eq
    exact IsPreconnected.subset_connectedComponent ((isPreconnected_univ (α := (Z₀_over ⊗ Z₀_over).left)).image _
      ((j₀ ⊗ₘ j₀) ≫ μ[Z_sch]).left.continuous.continuousOn) ⟨pt_00, Set.mem_univ _, h_inc⟩
  let ι₀ : Z₀_over ⟶ Z₀_over := Over.homMk (IsOpenImmersion.lift Z₀.ι (Z₀.ι ≫ ι[Z_sch].left) hι_mem)
    (by dsimp [Z₀_over]; rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, ι[Z_sch].w])
  let μ₀ : Z₀_over ⊗ Z₀_over ⟶ Z₀_over := Over.homMk (IsOpenImmersion.lift Z₀.ι ((j₀ ⊗ₘ j₀) ≫ μ[Z_sch]).left hμ_mem)
    (by dsimp [Z₀_over]; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact ((j₀ ⊗ₘ j₀) ≫ μ[Z_sch]).w)
  have hι₀ : ι₀ ≫ j₀ = j₀ ≫ ι[Z_sch] := OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hμ₀ : μ₀ ≫ j₀ = (j₀ ⊗ₘ j₀) ≫ μ[Z_sch] := OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _); have : Mono j₀ := Over.mono_of_mono_left j₀
  exact ⟨TauCeti.grpObjOfMono j₀ η₀ μ₀ ι₀ hη₀ hμ₀ hι₀, TauCeti.isMonHom_grpObjOfMono j₀ η₀ μ₀ ι₀ hη₀ hμ₀ hι₀, hgi, inferInstance⟩

/-- **Zariski density of `ℓ^∞`-torsion points**: over an algebraically closed field `k`, for any
abelian variety `B` and prime `ℓ` with `(ℓ : k) ≠ 0`, assuming `HasMulByDegree k` on abelian
varieties over `k`, every nonempty open subset `U ⊆ B` contains a `k`-point killed by some `ℓ ^ n`. -/
theorem dense_primePowerTorsion_algClosed {k : Type} [Field k] [IsAlgClosed k]
    (B : AbelianVariety k) (ℓ : ℕ) (hℓ_prime : Nat.Prime ℓ) (hℓ_ne : (ℓ : k) ≠ 0)
    (hMulBy : ∀ C : AbelianVariety k, HasMulByDegree k C)
    (U : TopologicalSpace.Opens B.toScheme) (hU : (U : Set B.toScheme).Nonempty) :
    ∃ (n : ℕ) (x : Over.mk (𝟙 (Spec (.of k))) ⟶ B.toOver),
      x ^ (ℓ ^ n) = 1 ∧ x.left (IsLocalRing.closedPoint k) ∈ (U : Set B.toScheme) := by
  let S0 : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k))); let pt0 : S0.left := IsLocalRing.closedPoint k
  let e1 := s0Iso k; let S : Set B.toScheme := { pt | ∃ (n : ℕ) (x : S0 ⟶ B.toOver), x ^ (ℓ ^ n) = 1 ∧ x.left pt0 = pt }
  let Z : Set B.toScheme := closure S; have hZ_closed : IsClosed Z := isClosed_closure
  let D := Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ_closed⟩
  let Z_sch : Over (Spec (.of k)) := Over.mk (D.subschemeι ≫ B.toOver.hom); let i : Z_sch ⟶ B.toOver := Over.homMk D.subschemeι
  have hZ_range : Set.range D.subschemeι = Z := D.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨Z, hZ_closed⟩)
  have : Subsingleton S0.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : AlgebraicGeometry.IsReduced S0.left := inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
  have : AlgebraicGeometry.IsReduced (𝟙_ (Over (Spec (.of k)))).left := isReduced_of_isOpenImmersion e1.inv.left
  obtain ⟨grpZ, hmonZ, hcommZ⟩ := exists_grpObj_closure_torsion B ℓ
  let : GrpObj Z_sch := grpZ; have : IsMonHom i := hmonZ; have : IsCommMonObj Z_sch := hcommZ
  have : IsReduced Z_sch.left := inferInstanceAs (IsReduced D.subscheme); have : LocallyOfFiniteType Z_sch.hom := by dsimp [Z_sch]; infer_instance
  have : IsLocallyNoetherian (Spec (.of k)) := inferInstance; have : IsLocallyNoetherian Z_sch.left := LocallyOfFiniteType.isLocallyNoetherian Z_sch.hom
  let Z₀ := Z_sch.left.connectedComponentOpen (η[Z_sch].left (e1.hom.left pt0)); let Z₀_over : Over (Spec (.of k)) := Over.mk (Z₀.ι ≫ Z_sch.hom)
  obtain ⟨grpZ₀, hmonZ₀, hgiZ₀, hclZ₀⟩ := exists_grpObj_identityComponent Z_sch
  let : GrpObj Z₀_over := grpZ₀; let j₀ : Z₀_over ⟶ Z_sch := Over.homMk Z₀.ι rfl
  have : IsMonHom j₀ := hmonZ₀; have : Mono j₀ := Over.mono_of_mono_left j₀
  have : IsProper Z₀_over.hom := by dsimp [Z₀_over, Z_sch]; infer_instance
  have : CompactSpace Z₀.toScheme := QuasiCompact.compactSpace_of_compactSpace Z₀_over.hom
  let Z₀_ab : AbelianVariety k := ⟨Z₀_over, grpZ₀, inferInstance, hgiZ₀⟩
  by_cases hZ_univ : Z = Set.univ
  · obtain ⟨pt, hptU, n, x, hx, rfl⟩ := (dense_iff_closure_eq.mpr hZ_univ).inter_open_nonempty U U.isOpen hU
    exact ⟨n, x, hx, hptU⟩
  · exfalso
    have : IsLocallyNoetherian B.toScheme := inferInstance; have : CompactSpace B.toScheme := QuasiCompact.compactSpace_of_compactSpace B.toOver.hom
    have : IsNoetherian B.toScheme := ⟨⟩; have : NoetherianSpace Z_sch.left := D.subschemeι.isClosedEmbedding.isEmbedding.noetherianSpace
    have : Finite (ConnectedComponents Z_sch.left) := finite_connectedComponents_of_noetherianSpace Z_sch.left
    let c := Nat.card (ConnectedComponents Z_sch.left)
    have hd_lt : Module.finrank k Z₀_ab.TangentSpace < Module.finrank k B.TangentSpace := by
      have hnd : ¬ DenseRange (Z₀.ι ≫ D.subschemeι) := fun h ↦ hZ_univ <| Set.univ_subset_iff.mp <|
        h.closure_eq ▸ closure_minimal (fun _ ⟨y, hy⟩ ↦ hy ▸ hZ_range ▸ ⟨Z₀.ι y, rfl⟩) hZ_closed
      have h3 := (D.subschemeι.isClosedEmbedding.comp hclZ₀.isClosedEmbedding).isInducing.topologicalKrullDim_lt
        hnd (topologicalKrullDim_ne_top_of_locallyOfFiniteType Z₀_over.hom)
      change topologicalKrullDim Z₀_ab.toScheme < topologicalKrullDim B.toScheme at h3
      rw [← AbelianVariety.dim_def, ← AbelianVariety.finrank_tangentSpace_eq_dim,
        ← AbelianVariety.dim_def, ← AbelianVariety.finrank_tangentSpace_eq_dim] at h3
      exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp h3)
    let n := c + 1; have hn : c < ℓ ^ (2 * n) := lt_of_lt_of_le (by omega : c < 2 * n) (Nat.lt_pow_self hℓ_prime.one_lt).le
    have hℓn_ne : ((ℓ ^ n : ℕ) : k) ≠ 0 := by simp [hℓ_ne]
    have h1_comp {H G : Over (Spec (.of k))} [MonObj H] [MonObj G] (φ : H ⟶ G) [IsMonHom φ] :
        (1 : S0 ⟶ H) ≫ φ = 1 := by simpa only [pow_zero] using pow_comp_isMonHom φ (1 : S0 ⟶ H) 0
    have h_card_ineq : Nat.card { x : S0 ⟶ B.toOver // x ^ (ℓ ^ n) = 1 } ≤
        c * Nat.card { y : S0 ⟶ Z₀_over // y ^ (ℓ ^ n) = 1 } := by
      have h_lift_Z (x : S0 ⟶ B.toOver) (hx : x ^ (ℓ ^ n) = 1) : ∃ x_Z : S0 ⟶ Z_sch, x_Z ≫ i = x ∧ x_Z ^ (ℓ ^ n) = 1 := by
        have hxZ : Set.range x.left ⊆ (⟨Z, hZ_closed⟩ : Closeds B.toScheme) := by
          rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a pt0]; exact subset_closure ⟨n, x, hx, rfl⟩
        let xZ_left := x.left.toImage ≫ Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset x.left hxZ)
        have hfac : xZ_left ≫ D.subschemeι = x.left := by
          dsimp only [xZ_left]; rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]; exact x.left.toImage_imageι
        let x_Z : S0 ⟶ Z_sch := Over.homMk xZ_left (by dsimp [Z_sch]; rw [← Category.assoc, hfac]; exact x.w)
        have hxi : x_Z ≫ i = x := OverMorphism.ext hfac; have : Mono i := Over.mono_of_mono_left i
        exact ⟨x_Z, hxi, by rw [← cancel_mono i, pow_comp_isMonHom, hxi, hx, h1_comp]⟩
      let T_B := { x : S0 ⟶ B.toOver // x ^ (ℓ ^ n) = 1 }; let T_0 := { y : S0 ⟶ Z₀_over // y ^ (ℓ ^ n) = 1 }
      have : Finite T_B := Nat.finite_of_card_ne_zero (by rw [mulBy_torsion_natCard_eq B (ℓ ^ n) hℓn_ne (hMulBy B)]; exact pow_ne_zero _ (pow_ne_zero n hℓ_prime.ne_zero))
      have : Finite T_0 := Nat.finite_of_card_ne_zero (by rw [mulBy_torsion_natCard_eq Z₀_ab (ℓ ^ n) hℓn_ne (hMulBy Z₀_ab)]; exact pow_ne_zero _ (pow_ne_zero n hℓ_prime.ne_zero))
      let compOf (x : T_B) : ConnectedComponents Z_sch.left := ConnectedComponents.mk ((h_lift_Z x.1 x.2).choose.left pt0)
      have h_fiber (K_c : ConnectedComponents Z_sch.left) : Nat.card { x : T_B // compOf x = K_c } ≤ Nat.card T_0 := by
        by_cases hne : Nonempty { x : T_B // compOf x = K_c }
        · obtain ⟨⟨x₀, hx₀⟩⟩ := hne; let x₀_Z := (h_lift_Z x₀.1 x₀.2).choose
          have hx₀_m : x₀_Z ^ (ℓ ^ n) = 1 := (h_lift_Z x₀.1 x₀.2).choose_spec.2
          let h_map : { x : T_B // compOf x = K_c } → T_0 := fun ⟨x, hx⟩ ↦
            let x_Z := (h_lift_Z x.1 x.2).choose; let d_Z : S0 ⟶ Z_sch := x₀_Z⁻¹ * x_Z
            have hd_mem : Set.range d_Z.left ⊆ Set.range Z₀.ι := by
              rintro _ ⟨a, rfl⟩
              rw [Subsingleton.elim a pt0, Scheme.Opens.range_ι]; dsimp only [Z₀]; rw [Scheme.coe_connectedComponentOpen]
              let t := lift (toUnit Z_sch ≫ e1.inv ≫ x₀_Z⁻¹) (𝟙 Z_sch) ≫ μ[Z_sch]
              have h_t_x0 : t.left (x₀_Z.left pt0) = η[Z_sch].left (e1.hom.left pt0) := by
                rw [← Scheme.Hom.comp_apply, ← Over.comp_left,
                  show x₀_Z ≫ t = 1 by rw [← Category.assoc, comp_lift, Category.comp_id, point_comp_toUnit_inv]; exact inv_mul_cancel x₀_Z,
                  show (1 : S0 ⟶ Z_sch) = e1.hom ≫ η[Z_sch] by change toUnit S0 ≫ η[Z_sch] = _; rw [Subsingleton.elim (toUnit S0) e1.hom]]; rfl
              have h_t_x : t.left (x_Z.left pt0) = d_Z.left pt0 := by
                rw [← Scheme.Hom.comp_apply, ← Over.comp_left,
                  show x_Z ≫ t = d_Z by rw [← Category.assoc, comp_lift, Category.comp_id, point_comp_toUnit_inv]; rfl]
              exact (IsPreconnected.subset_connectedComponent (isPreconnected_connectedComponent.image t.left t.left.continuous.continuousOn)
                ⟨x₀_Z.left pt0, mem_connectedComponent, h_t_x0⟩)
                ⟨x_Z.left pt0, (ConnectedComponents.coe_eq_coe.mp (hx.trans hx₀.symm)) ▸ mem_connectedComponent, h_t_x⟩
            let d₀ : S0 ⟶ Z₀_over := Over.homMk (IsOpenImmersion.lift Z₀.ι d_Z.left hd_mem)
              (by dsimp [Z₀_over]; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact d_Z.w)
            ⟨d₀, by rw [← cancel_mono j₀, pow_comp_isMonHom,
                      show d₀ ≫ j₀ = d_Z from OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _), h1_comp]
                    dsimp [d_Z]
                    rw [mul_pow, inv_pow, hx₀_m, inv_one, one_mul, (h_lift_Z x.1 x.2).choose_spec.2]⟩
          let h_map_j (z : { x : T_B // compOf x = K_c }) : (h_map z).1 ≫ j₀ = x₀_Z⁻¹ * (h_lift_Z z.1.1 z.1.2).choose :=
            OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
          exact Nat.card_le_card_of_injective h_map fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq ↦ Subtype.ext (Subtype.ext (by
            rw [← (h_lift_Z x₁.1 x₁.2).choose_spec.1, ← (h_lift_Z x₂.1 x₂.2).choose_spec.1,
              mul_left_cancel ((h_map_j ⟨x₁, hx₁⟩).symm.trans ((congrArg (fun (z : T_0) ↦ z.1 ≫ j₀) heq).trans (h_map_j ⟨x₂, hx₂⟩)))]))
        · have : IsEmpty { x : T_B // compOf x = K_c } := not_nonempty_iff.mp hne; simp
      have : ∀ K_c, Finite { x : T_B // compOf x = K_c } := fun _ ↦ inferInstance
      have : Fintype (ConnectedComponents Z_sch.left) := Fintype.ofFinite _
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv compOf).symm, Nat.card_sigma]
      exact (Finset.sum_le_sum fun K_c _ ↦ h_fiber K_c).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card])
    rw [mulBy_torsion_natCard_eq B (ℓ ^ n) hℓn_ne (hMulBy B), mulBy_torsion_natCard_eq Z₀_ab (ℓ ^ n) hℓn_ne (hMulBy Z₀_ab)] at h_card_ineq
    have hpow_le : (ℓ ^ n) ^ (2 * Module.finrank k Z₀_ab.TangentSpace + 2) ≤ (ℓ ^ n) ^ (2 * Module.finrank k B.TangentSpace) :=
      Nat.pow_le_pow_right (pow_pos hℓ_prime.pos n) (by omega)
    have h_gt : c * (ℓ ^ n) ^ (2 * Module.finrank k Z₀_ab.TangentSpace) < (ℓ ^ n) ^ (2 * Module.finrank k Z₀_ab.TangentSpace + 2) := by
      have h1 := Nat.mul_lt_mul_of_pos_right hn (pow_pos (pow_pos hℓ_prime.pos n) (2 * Module.finrank k Z₀_ab.TangentSpace))
      rwa [show ℓ ^ (2 * n) * (ℓ ^ n) ^ (2 * Module.finrank k Z₀_ab.TangentSpace) = (ℓ ^ n) ^ (2 * Module.finrank k Z₀_ab.TangentSpace + 2) by
        rw [pow_add (ℓ ^ n) (2 * Module.finrank k Z₀_ab.TangentSpace) 2, mul_comm ((ℓ ^ n) ^ _), ← pow_mul ℓ n 2, mul_comm n 2]] at h1
    omega

end Lib.AlgebraicGeometry.AbelianScheme
