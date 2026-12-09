module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferProduct
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferSkolem
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Algebra.Group.Units

/-!
# Alignment of local splittings away from `v₀` for `SupercuspidalJLTransfer`

Extracted from `SupercuspidalJLTransferAway` to respect the 400-LOC limit:
`isHomeomorph_iff_homeomorph`, `isHomeomorph_trans`, `isHomeomorph_symm`, `exists_gl2_align`, and
`isOpen_and_isCompact_awayComap`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma isHomeomorph_iff_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ Y) :
    IsHomeomorph e ↔ Continuous e ∧ Continuous e.symm := by
  rw [isHomeomorph_iff_exists_inverse]
  exact ⟨fun ⟨hc, g, hl, hr, hgc⟩ ↦ ⟨hc, by convert hgc using 1; ext y; exact e.injective (by rw [e.apply_symm_apply, hr])⟩,
    fun ⟨hc, hsc⟩ ↦ ⟨hc, e.symm, fun x ↦ e.left_inv x, fun y ↦ e.right_inv y, hsc⟩⟩

lemma isHomeomorph_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {e₁ : X ≃ Y} {e₂ : Y ≃ Z}
    (h₁ : IsHomeomorph e₁) (h₂ : IsHomeomorph e₂) : IsHomeomorph (e₁.trans e₂) := by
  rw [isHomeomorph_iff_homeomorph] at h₁ h₂ ⊢
  exact ⟨h₂.1.comp h₁.1, h₁.2.comp h₂.2⟩

lemma isHomeomorph_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X ≃ Y} (h : IsHomeomorph e) : IsHomeomorph e.symm := by
  rw [isHomeomorph_iff_homeomorph] at h ⊢; exact ⟨h.2, h.1⟩

omit [NumberField.IsTotallyReal F] in
lemma exists_gl2_align (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_loc : ∀ w : New.FinPlace F, w ≠ v₀ →
      D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (e_split : ∀ w : New.FinPlace F, w ≠ v₀ →
      D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K : Subgroup (quatAwaySubgroup D v₀))
    (hK_open : IsOpen (K : Set (quatAwaySubgroup D v₀)))
    (e_away : quatAwaySubgroup D v₀ ≃* gl2AwaySubgroup v₀)
    (he_homeo : IsHomeomorph e_away)
    (he_eval : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (g : quatAwaySubgroup D v₀),
      (e_away g).1.map (New.evalAt w) = Units.map (e_split w hw).toMonoidHom (D.evalAt w g.1))
    (S_ex : Finset (New.FinPlace F))
    (hK_max : ∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S_ex →
      ∀ u ∈ K, ∃ M : GL (Fin 2) (New.LocInt w),
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M =
          Units.map (φ_loc w hw).toMonoidHom (D.evalAt w u.1)) :
    ∃ U : gl2AwaySubgroup v₀, ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : quatAwaySubgroup D v₀),
      (U.1.map (New.evalAt w)) * ((e_away x).1.map (New.evalAt w)) * (U.1.map (New.evalAt w))⁻¹ =
        Units.map (φ_loc w hw).toMonoidHom (D.evalAt w x.1) := by
  classical
  let eGL := gl2ProductEquiv (F := F) v₀
  have heGL_hom := (isHomeomorph_iff_homeomorph eGL.toEquiv).mp (isHomeomorph_gl2ProductEquiv v₀)
  have he_hom := (isHomeomorph_iff_homeomorph e_away.toEquiv).mp he_homeo
  let L_prod : Set (gl2AwaySubgroup v₀ × GL (Fin 2) (New.LocField v₀)) :=
    (e_away '' (K : Set (quatAwaySubgroup D v₀))) ×ˢ (New.localIntGL (Fin 2) v₀ : Set _)
  let L : Subgroup (GL (Fin 2) (New.𝔸f F)) :=
    ((K.map e_away.toMonoidHom).prod (New.localIntGL (Fin 2) v₀)).comap eGL.toMonoidHom
  have hK_img_open : IsOpen (e_away '' (K : Set (quatAwaySubgroup D v₀))) := by
    rw [show e_away '' (K : Set _) = e_away.symm ⁻¹' (K : Set _) by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨_, hy, e_away.apply_symm_apply y⟩⟩]
    exact hK_open.preimage he_hom.2
  have hL_open : IsOpen (L : Set (GL (Fin 2) (New.𝔸f F))) :=
    (hK_img_open.prod (New.isOpen_localIntGL v₀)).preimage heGL_hom.1
  obtain ⟨T₁, hT₁⟩ := exists_finset_singleGL_le_of_isOpen L hL_open
  have hsk (w : New.FinPlace F) (hw : w ≠ v₀) :
      ∃ h : GL (Fin 2) (New.LocField w), ∀ x : D.atFinPlace w,
        φ_loc w hw x = h.1 * e_split w hw x * h.inv := by
    obtain ⟨h, hh⟩ := skolem_noether_mat2 ((e_split w hw).symm.trans (φ_loc w hw))
    exact ⟨h, fun x ↦ by simpa using hh (e_split w hw x)⟩
  choose h_loc hh_loc using hsk
  have hh_unit (w : New.FinPlace F) (hw : w ≠ v₀) (u : (D.atFinPlace w)ˣ) :
      Units.map (φ_loc w hw).toMonoidHom u =
        h_loc w hw * Units.map (e_split w hw).toMonoidHom u * (h_loc w hw)⁻¹ := by
    apply Units.ext; exact hh_loc w hw u.1
  have hconj_good (w : New.FinPlace F) (hw : w ≠ v₀) (hw1 : w ∉ T₁) (hwS : w ∉ S_ex) :
      ∃ u_w : GL (Fin 2) (New.LocField w), u_w ∈ New.localIntGL (Fin 2) w ∧
        ∀ x : (D.atFinPlace w)ˣ,
          Units.map (φ_loc w hw).toMonoidHom x =
            u_w * Units.map (e_split w hw).toMonoidHom x * u_w⁻¹ := by
    have hconj : ∀ k ∈ New.localIntGL (Fin 2) w, h_loc w hw * k * (h_loc w hw)⁻¹ ∈ New.localIntGL (Fin 2) w := by
      intro k hk
      have hmem : eGL (New.singleGL w k) ∈ L_prod := hT₁ w hw1 k hk
      obtain ⟨y, hyK, hy_eq⟩ := hmem.1
      obtain ⟨M, hM⟩ := hK_max w hw hwS y hyK
      have heq_sub : (e_away y).1 = New.singleGL w k := by
        rw [hy_eq]; simp [eGL, gl2ProductEquiv, New.evalAt_singleGL_of_ne hw.symm, map_one]
      have hev_eq : (e_away y).1.map (New.evalAt w) = k := by
        rw [heq_sub, New.evalAt_singleGL]
      rw [← hev_eq, he_eval w hw y, ← hh_unit w hw (D.evalAt w y.1), ← hM]
      exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
    obtain ⟨c, u_w, hu_int, hcu⟩ := skolem_noether_int_of_conj_localIntGL w (h_loc w hw) hconj
    refine ⟨u_w, hu_int, fun x ↦ ?_⟩
    have hsc (d : (New.LocField w)ˣ) (M : GL (Fin 2) (New.LocField w)) :
        Matrix.GeneralLinearGroup.scalar (Fin 2) d * M =
          M * Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    let s := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := New.LocField w)
    let y := Units.map (e_split w hw).toMonoidHom x
    rw [hh_unit w hw x, hcu]
    calc (s c * u_w) * y * (s c * u_w)⁻¹
        = (u_w * s c) * y * (s c⁻¹ * u_w⁻¹) := by rw [hsc c u_w, _root_.mul_inv_rev, ← map_inv]
      _ = (u_w * s c) * y * (u_w⁻¹ * s c⁻¹) := by rw [hsc c⁻¹ u_w⁻¹]
      _ = u_w * (s c * y) * u_w⁻¹ * s c⁻¹ := by simp only [mul_assoc]
      _ = u_w * (y * s c) * u_w⁻¹ * s c⁻¹ := by rw [hsc c y]
      _ = u_w * y * (s c * u_w⁻¹) * s c⁻¹ := by simp only [mul_assoc]
      _ = u_w * y * (u_w⁻¹ * s c) * s c⁻¹ := by rw [hsc c u_w⁻¹]
      _ = u_w * y * u_w⁻¹ * (s c * s c⁻¹) := by simp only [mul_assoc]
      _ = u_w * y * u_w⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
  let S_bad := S_ex ∪ T₁
  let u_fn : ∀ w : New.FinPlace F, GL (Fin 2) (New.LocField w) := fun w ↦
    if hw : w = v₀ then 1
    else if hw' : w ∈ S_bad then h_loc w hw
    else Classical.choose (hconj_good w hw (fun h ↦ hw' (Finset.mem_union_right _ h))
      (fun h ↦ hw' (Finset.mem_union_left _ h)))
  have hu_cofin : ∀ᶠ w in Filter.cofinite, u_fn w ∈ New.localIntGL (Fin 2) w := by
    refine Filter.eventually_cofinite.mpr ((insert v₀ S_bad).finite_toSet.subset fun w hw ↦ ?_)
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, not_or] at hnot
    apply hw
    dsimp [u_fn]
    simp only [hnot.1, hnot.2, ↓reduceDIte]
    exact (Classical.choose_spec (hconj_good w hnot.1
      (fun h ↦ hnot.2 (Finset.mem_union_right _ h))
      (fun h ↦ hnot.2 (Finset.mem_union_left _ h)))).1
  obtain ⟨U₀, hU₀⟩ := gl2OfLocal u_fn hu_cofin
  refine ⟨⟨U₀, by change U₀.map (New.evalAt v₀) = 1; rw [hU₀ v₀]; simp [u_fn]⟩, fun w hw x ↦ ?_⟩
  rw [hU₀ w, he_eval w hw x]
  dsimp [u_fn]
  simp only [hw, ↓reduceDIte]
  split_ifs with hbad
  · exact (hh_unit w hw (D.evalAt w x.1)).symm
  · exact ((Classical.choose_spec (hconj_good w hw
      (fun h ↦ hbad (Finset.mem_union_right _ h))
      (fun h ↦ hbad (Finset.mem_union_left _ h)))).2 (D.evalAt w x.1)).symm

omit [NumberField.IsTotallyReal F] in
lemma isOpen_and_isCompact_awayComap {D : QuatAlg F} {v₀ : New.FinPlace F}
    {K : Subgroup D.QuatAdelic} (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_cpt : IsCompact (K : Set D.QuatAdelic)) :
    IsOpen (K.comap (quatAwaySubgroup D v₀).subtype : Set (quatAwaySubgroup D v₀)) ∧
      IsCompact (K.comap (quatAwaySubgroup D v₀).subtype : Set (quatAwaySubgroup D v₀)) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : T2Space (D.atFinPlace v₀) :=
    Topology.IsEmbedding.t2Space
      ⟨Topology.IsInducing.induced _, (QuaternionAlgebra.equivTuple _ _ _).injective⟩
  have hcl : IsClosed (quatAwaySubgroup D v₀ : Set D.QuatAdelic) :=
    isClosed_singleton.preimage (continuous_evalAt_quat D v₀)
  exact ⟨hK_open.preimage continuous_subtypeVal, hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK_cpt⟩

end Lib.HilbertGalois.SJL
