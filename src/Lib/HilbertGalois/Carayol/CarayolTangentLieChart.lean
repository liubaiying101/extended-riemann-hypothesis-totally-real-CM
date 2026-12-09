module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
lemma carayol_exists_lieChart_with_quatAct {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
    {B : CommRingCat} [IsLocalRing B] (s : Spec B ⟶ S) :
    ∃ (V : X.total.left.Opens) (z : Fin (carayolAbelianDim F) → Γ(X.total.left, V))
      (mE : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B)
      (mD : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B),
      (∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
        New.IsLieChart X.total t V z fun a ↦ (mE a).map φ) ∧
      (∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
        ∀ {C' : CommRingCat} {ψ : C ⟶ C'} [New.IsSqZeroExt ψ] {y : Over.mk t ⟶ X.total},
          New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
          New.tangentCoords z (y ≫ X.quatAct q) = (mD q).map φ *ᵥ New.tangentCoords z y) ∧
      (∀ q₁ q₂, mD (q₁ + q₂) = mD q₁ + mD q₂) ∧
      (∀ q₁ q₂, mD (q₁ * q₂) = mD q₁ * mD q₂) ∧
      mD 1 = 1 ∧
      (∀ a : 𝓞 F, mD ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
        mE (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a)) ∧
      (∀ a q, mE a * mD q = mD q * mE a) ∧
      (∀ a₁ a₂, mE (a₁ + a₂) = mE a₁ + mE a₂) ∧
      (∀ a₁ a₂, mE (a₁ * a₂) = mE a₁ * mE a₂) ∧
      mE 1 = 1 := by
  let g := carayolAbelianDim F
  obtain ⟨V, z, mE, h_jac⟩ := New.exists_isLieChart (O := 𝓞 (cmCompositum F d)) X.relative_dim s
  have h_lie_s : New.IsLieChart X.total s V z (fun a ↦ (mE a).map (𝟙 B)) := h_jac (by simp)
  have h_etale : New.IsEtaleChart X.total.hom V z := h_lie_s.isEtaleChart
  let B_u := CommRingCat.of (TrivSqZeroExt B (Fin g → B))
  let ι_u : B ⟶ B_u := CommRingCat.ofHom (TrivSqZeroExt.inlHom B (Fin g → B))
  let π_u : B_u ⟶ B := CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (Fin g → B)).toRingHom
  have h_in_u : New.LandsIn (0 : Over.mk (Spec.map ι_u ≫ s) ⟶ X.total).left V :=
    (h_jac (φ := ι_u) rfl).zero_landsIn (by rw [Spec.map_id, Category.id_comp])
  obtain ⟨Y_u, ⟨hYu_inf, hYu_coords⟩, -⟩ :=
    h_etale.existsUnique_tangentCoords_eq h_in_u New.isSqZeroExt_fstHom
      (fun k ↦ TrivSqZeroExt.inr (Pi.single k 1)) (fun _ ↦ rfl)
  have hYu_inf_q (q : 𝒪.carrier) : New.IsInfinitesimal π_u (Y_u ≫ X.quatAct q) := by
    have _ := X.quatAct_linear q
    have h1 := congrArg (· ≫ X.quatAct q) hYu_inf
    rw [Category.assoc, AddMonObj.zero_comp] at h1
    exact h1
  let mD (q : 𝒪.carrier) : Matrix (Fin g) (Fin g) B :=
    fun i j ↦ (New.tangentCoords z (Y_u ≫ X.quatAct q) i).snd j
  have h_fst_q (q : 𝒪.carrier) (i : Fin g) :
      (New.tangentCoords z (Y_u ≫ X.quatAct q) i).fst = 0 :=
    New.IsEtaleChart.map_tangentCoords_eq_zero h_in_u (hYu_inf_q q) i
  have hmD : ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      ∀ {C' : CommRingCat} {ψ : C ⟶ C'} [New.IsSqZeroExt ψ] {y : Over.mk t ⟶ X.total},
        New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z (y ≫ X.quatAct q) = (mD q).map φ *ᵥ New.tangentCoords z y := by
    intro C t φ ht C' ψ hψ y hy q
    subst ht
    have h_in_C : New.LandsIn (0 : Over.mk (Spec.map φ ≫ s) ⟶ X.total).left V :=
      (h_jac (φ := φ) rfl).zero_landsIn (by rw [Spec.map_id, Category.id_comp])
    algebraize [φ.hom]
    let L : Fin g → C := New.tangentCoords z y
    have hL (j : Fin g) : ψ (L j) = 0 := New.IsEtaleChart.map_tangentCoords_eq_zero h_in_C hy j
    let χ : TrivSqZeroExt B (Fin g → B) →ₐ[B] C :=
      TrivSqZeroExt.liftEquivOfComm ⟨Fintype.linearCombination B L, fun v v' ↦
        hψ.mul_eq_zero (by simp [Fintype.linearCombination_apply, Algebra.smul_def, hL])
          (by simp [Fintype.linearCombination_apply, Algebra.smul_def, hL])⟩
    let a : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk (Spec.map ι_u ≫ s) :=
      Over.homMk (Spec.map (CommRingCat.ofHom χ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (Spec.map ι_u ≫ s) = Spec.map φ ≫ s
        rw [← Category.assoc, ← Spec.map_comp]
        congr 2
        ext b
        exact χ.commutes b)
    have ha_Yu : a ≫ Y_u = y := by
      refine (h_etale.existsUnique_tangentCoords_eq h_in_C hψ L hL).unique ⟨?_, ?_⟩ ⟨hy, rfl⟩
      · refine hYu_inf.precomp a rfl (φ ≫ ψ) ?_
        ext x
        change ψ (χ x) = ψ (φ x.fst)
        have hχ : χ x = algebraMap B C x.fst + ∑ j, x.snd j • L j := by
          simp [χ, TrivSqZeroExt.lift, Fintype.linearCombination_apply]
        rw [hχ, map_add, map_sum, Finset.sum_eq_zero (fun j _ ↦ by
          rw [Algebra.smul_def, map_mul, hL j, mul_zero]), add_zero]
        rfl
      · rw [New.IsEtaleChart.tangentCoords_comp h_in_u hYu_inf a rfl]
        ext i
        rw [hYu_coords]
        change χ (TrivSqZeroExt.inr (Pi.single i (1 : B))) = L i
        simp [χ, TrivSqZeroExt.lift, Fintype.linearCombination_apply, Algebra.smul_def,
          Pi.single_apply]
    have h_comp := New.IsEtaleChart.tangentCoords_comp (z := z) h_in_u (hYu_inf_q q) a rfl
    rw [← Category.assoc, ha_Yu] at h_comp
    rw [h_comp]
    ext i
    have hfst := h_fst_q q i
    have hχ' (z₀ : TrivSqZeroExt B (Fin g → B)) :
        χ z₀ = algebraMap B C z₀.fst + ∑ j, z₀.snd j • L j := by
      simp [χ, TrivSqZeroExt.lift, Fintype.linearCombination_apply]
    change χ (New.tangentCoords z (Y_u ≫ X.quatAct q) i) = _
    rw [hχ', hfst, map_zero, zero_add]
    simp [Matrix.mulVec, dotProduct, mD, L, Algebra.smul_def]
    rfl
  have h_mat_ext {M₁ M₂ : Matrix (Fin g) (Fin g) B}
      (h : M₁.map ι_u *ᵥ New.tangentCoords z Y_u = M₂.map ι_u *ᵥ New.tangentCoords z Y_u) :
      M₁ = M₂ := by
    ext i j
    have hi := congrArg (fun v : Fin g → TrivSqZeroExt B (Fin g → B) ↦ (v i).snd j) h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hYu_coords, ι_u,
      CommRingCat.hom_ofHom] at hi
    have h_inl (x : B) : TrivSqZeroExt.inlHom (↑B) (Fin g → ↑B) x = TrivSqZeroExt.inl x := rfl
    have h_snd (z : TrivSqZeroExt (↑B) (Fin g → ↑B)) :
        z.snd = TrivSqZeroExt.sndHom (↑B) (Fin g → ↑B) z := rfl
    have h_term (a : B) (k : Fin g) :
        ((TrivSqZeroExt.inl a * TrivSqZeroExt.inr (Pi.single k (1 : B) : Fin g → B) :
          TrivSqZeroExt B (Fin g → B)).snd) j =
          if j = k then a else 0 := by
      rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr]
      simp [Pi.single_apply]
    simp_rw [h_inl] at hi
    rw [h_snd, h_snd, map_sum, map_sum] at hi
    simp only [TrivSqZeroExt.sndHom_apply, Finset.sum_apply, h_term] at hi
    simpa using hi
  have h_lie_u := h_jac (φ := ι_u) rfl
  have h_smul_u (a : 𝓞 (cmCompositum F d)) {y : Over.mk (Spec.map ι_u ≫ s) ⟶ X.total}
      (hy : New.IsInfinitesimal π_u y) :
      New.tangentCoords z (a • y) = (mE a).map ι_u *ᵥ New.tangentCoords z y := by
    simpa using ((h_lie_u.2 (φ := 𝟙 B_u) (by rw [Spec.map_id, Category.id_comp])).2 hy).1 a
  have h_add_u {y₁ y₂ : Over.mk (Spec.map ι_u ≫ s) ⟶ X.total}
      (hy₁ : New.IsInfinitesimal π_u y₁) (hy₂ : New.IsInfinitesimal π_u y₂) :
      New.tangentCoords z (y₁ + y₂) = New.tangentCoords z y₁ + New.tangentCoords z y₂ :=
    h_lie_u.tangentCoords_add (by rw [Spec.map_id, Category.id_comp]) hy₁ hy₂
  refine ⟨V, z, mE, mD, fun ht ↦ h_jac ht, fun ht ↦ hmD ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q₁ q₂
    refine h_mat_ext ?_
    have hadd : (mD q₁ + mD q₂).map ι_u = (mD q₁).map ι_u + (mD q₂).map ι_u :=
      Matrix.map_add ι_u (map_add _) (mD q₁) (mD q₂)
    rw [hadd, Matrix.add_mulVec, ← hmD rfl hYu_inf q₁,
      ← hmD rfl hYu_inf q₂, ← h_add_u (hYu_inf_q q₁) (hYu_inf_q q₂), ← AddMonObj.comp_add,
      ← X.quatAct_add, hmD rfl hYu_inf]
  · intro q₁ q₂
    refine h_mat_ext ?_
    have hmul : (mD q₁ * mD q₂).map ι_u = (mD q₁).map ι_u * (mD q₂).map ι_u :=
      Matrix.map_mul (f := ι_u.hom)
    rw [hmul, ← Matrix.mulVec_mulVec, ← hmD rfl hYu_inf q₂,
      ← hmD rfl (hYu_inf_q q₂) q₁, Category.assoc, ← X.quatAct_mul, hmD rfl hYu_inf]
  · refine h_mat_ext ?_
    have hone : (1 : Matrix (Fin g) (Fin g) B).map ι_u = 1 :=
      Matrix.map_one ι_u.hom (map_zero _) (map_one _)
    rw [← hmD rfl hYu_inf 1, X.quatAct_one, Category.comp_id, hone, Matrix.one_mulVec]
  · intro a
    refine h_mat_ext ?_
    rw [← hmD rfl hYu_inf, X.quatAct_int, New.ModuleObj.comp_smul, Category.comp_id,
      h_smul_u _ hYu_inf]
  · intro a q
    refine h_mat_ext ?_
    have hlin := X.quatAct_linear q
    have hmul₁ : (mE a * mD q).map ι_u = (mE a).map ι_u * (mD q).map ι_u :=
      Matrix.map_mul (f := ι_u.hom)
    have hmul₂ : (mD q * mE a).map ι_u = (mD q).map ι_u * (mE a).map ι_u :=
      Matrix.map_mul (f := ι_u.hom)
    rw [hmul₁, hmul₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hmD rfl hYu_inf q,
      ← h_smul_u a (hYu_inf_q q), ← h_smul_u a hYu_inf, ← hmD rfl (hYu_inf.smul a) q,
      hlin.smul_comp]
  · intro a₁ a₂
    refine h_mat_ext ?_
    have hadd : (mE a₁ + mE a₂).map ι_u = (mE a₁).map ι_u + (mE a₂).map ι_u :=
      Matrix.map_add ι_u (map_add _) (mE a₁) (mE a₂)
    rw [hadd, Matrix.add_mulVec, ← h_smul_u a₁ hYu_inf,
      ← h_smul_u a₂ hYu_inf, ← h_add_u (hYu_inf.smul a₁) (hYu_inf.smul a₂), ← add_smul,
      h_smul_u _ hYu_inf]
  · intro a₁ a₂
    refine h_mat_ext ?_
    have hmul : (mE a₁ * mE a₂).map ι_u = (mE a₁).map ι_u * (mE a₂).map ι_u :=
      Matrix.map_mul (f := ι_u.hom)
    rw [hmul, ← Matrix.mulVec_mulVec, ← h_smul_u a₂ hYu_inf,
      ← h_smul_u a₁ (hYu_inf.smul a₂), ← mul_smul, h_smul_u _ hYu_inf]
  · refine h_mat_ext ?_
    have hone : (1 : Matrix (Fin g) (Fin g) B).map ι_u = 1 :=
      Matrix.map_one ι_u.hom (map_zero _) (map_one _)
    rw [← h_smul_u 1 hYu_inf, one_smul, hone, Matrix.one_mulVec]

lemma carayol_idem_finrank_eq_of_ringHom {g : ℕ} {B K : Type*}
    [CommRing B] [IsLocalRing B] [Field K] (φ : B →+* K)
    {e : Matrix (Fin g) (Fin g) B} (he : e * e = e) :
    Module.finrank K (LinearMap.range (e.map φ).mulVecLin) =
      Module.finrank B (LinearMap.range e.mulVecLin) := by
  let f : (Fin g → B) →ₗ[B] (Fin g → B) := e.mulVecLin
  have hf_idem (v : Fin g → B) : f (f v) = f v := by
    change e *ᵥ (e *ᵥ v) = e *ᵥ v
    rw [Matrix.mulVec_mulVec, he]
  let P : Submodule B (Fin g → B) := LinearMap.range f
  let Q : Submodule B (Fin g → B) := LinearMap.ker f
  have hPQ : IsCompl P Q := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨⟨v, hv⟩, hx⟩ ↦ ?_),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)⟩
    · have h1 : f x = x := by rw [← hv]; exact hf_idem v
      exact h1.symm.trans hx
    · rw [← add_sub_cancel (f v) v]
      exact Submodule.add_mem_sup ⟨v, rfl⟩
        (by change f (v - f v) = 0; rw [map_sub, hf_idem v, sub_self])
  have _ : Module.Projective B P :=
    Module.Projective.of_split (Submodule.subtype P)
      (LinearMap.codRestrict P f fun v ↦ ⟨v, rfl⟩)
      (by ext ⟨_, v, rfl⟩; exact congrFun (hf_idem v) _)
  have _ : Module.Projective B Q :=
    Module.Projective.of_split (Submodule.subtype Q)
      (LinearMap.codRestrict Q (LinearMap.id - f) fun v ↦ by
        change f (v - f v) = 0; rw [map_sub, hf_idem v, sub_self])
      (by ext ⟨x, hx⟩; exact congrFun (by change x - f x = x; rw [show f x = 0 from hx, sub_zero]) _)
  have _ : Module.Finite B P :=
    Module.Finite.of_surjective f.rangeRestrict (fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩)
  have _ : Module.Finite B Q := Module.Finite.of_surjective
    ((LinearMap.id - f).codRestrict Q fun v ↦ by
      change f (v - f v) = 0; rw [map_sub, hf_idem v, sub_self])
    (fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext (by change x - f x = x; rw [show f x = 0 from hx, sub_zero])⟩)
  have _ : Module.Free B P := Module.free_of_flat_of_isLocalRing
  have _ : Module.Free B Q := Module.free_of_flat_of_isLocalRing
  let bP := Module.Free.chooseBasis B P
  let bQ := Module.Free.chooseBasis B Q
  let ιP := Module.Free.ChooseBasisIndex B P
  let ιQ := Module.Free.ChooseBasisIndex B Q
  let ePQ := Submodule.prodEquivOfIsCompl P Q hPQ
  let b : Module.Basis (ιP ⊕ ιQ) B (Fin g → B) := (bP.prod bQ).map ePQ
  let bstd := Pi.basisFun B (Fin g)
  let M : Matrix (Fin g) (ιP ⊕ ιQ) B := bstd.toMatrix b
  let M' : Matrix (ιP ⊕ ιQ) (Fin g) B := b.toMatrix bstd
  have hM'M : M' * M = 1 := by simp [M, M']
  have hMM' : M * M' = 1 := by simp [M, M']
  let MK : Matrix (Fin g) (ιP ⊕ ιQ) K := M.map φ
  let M'K : Matrix (ιP ⊕ ιQ) (Fin g) K := M'.map φ
  have hM'MK : M'K * MK = 1 := by
    rw [← Matrix.map_mul, hM'M, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hMM'K : MK * M'K = 1 := by
    rw [← Matrix.map_mul, hMM', Matrix.map_one φ (map_zero φ) (map_one φ)]
  let eqK : (ιP ⊕ ιQ → K) ≃ₗ[K] (Fin g → K) :=
    LinearEquiv.ofLinearMap MK.mulVecLin M'K.mulVecLin
      (LinearMap.ext fun v ↦ by
        change MK *ᵥ (M'K *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hMM'K, Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        change M'K *ᵥ (MK *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hM'MK, Matrix.one_mulVec])
  have hM_apply (i : Fin g) (x : ιP ⊕ ιQ) : M i x = b x i := by
    simp [M, bstd, Module.Basis.toMatrix_apply]
  let fK : (Fin g → K) →ₗ[K] (Fin g → K) := (e.map φ).mulVecLin
  have hcol_P (j : ιP) : fK (eqK (Pi.single (Sum.inl j) 1)) = eqK (Pi.single (Sum.inl j) 1) := by
    have hbP : f (b (Sum.inl j)) = b (Sum.inl j) := by
      have hm : b (Sum.inl j) ∈ P := by simp [b, ePQ]
      obtain ⟨v, hv⟩ := hm
      rw [← hv]; exact hf_idem v
    ext i
    have hi := congrArg φ (congrFun hbP i)
    simpa [fK, f, eqK, MK, hM_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hcol_Q (j : ιQ) : fK (eqK (Pi.single (Sum.inr j) 1)) = 0 := by
    have hbQ : f (b (Sum.inr j)) = 0 := by simp [b, ePQ, Q]
    ext i
    have hi := congrArg φ (congrFun hbQ i)
    simpa [fK, f, eqK, MK, hM_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  let projP : (ιP ⊕ ιQ → K) →ₗ[K] (ιP → K) :=
    { toFun := fun v j ↦ v (Sum.inl j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let inclP : (ιP → K) →ₗ[K] (ιP ⊕ ιQ → K) :=
    { toFun := fun v ↦ Sum.elim v 0
      map_add' := fun _ _ ↦ by ext x; cases x <;> simp
      map_smul' := fun _ _ ↦ by ext x; cases x <;> simp }
  have h_conj (v : ιP ⊕ ιQ → K) : fK (eqK v) = eqK (inclP (projP v)) := by
    have hv : v = ∑ x : ιP ⊕ ιQ, v x • Pi.single x (1 : K) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, map_sum, Fintype.sum_sum_type]
    have hsum1 : ∑ j : ιP, fK (eqK (v (Sum.inl j) • Pi.single (Sum.inl j) 1)) =
        eqK (inclP (projP v)) := by
      simp_rw [map_smul, hcol_P, ← map_smul, ← map_sum]
      congr 1
      ext x
      cases x with
      | inl j => simp [inclP, projP, Finset.sum_apply, Pi.single_apply]
      | inr j => simp [inclP, Finset.sum_apply]
    have hsum2 : ∑ j : ιQ, fK (eqK (v (Sum.inr j) • Pi.single (Sum.inr j) 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, map_smul, hcol_Q, smul_zero]
    rw [hsum1, hsum2, add_zero]
  have h_range : LinearMap.range fK = LinearMap.range (eqK.toLinearMap.comp inclP) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, rfl⟩ := eqK.surjective x
      exact ⟨projP v, (h_conj v).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨eqK (inclP w), ?_⟩
      rw [h_conj]
      rfl
  have h_inj : Function.Injective (eqK.toLinearMap.comp inclP) :=
    eqK.injective.comp fun w₁ w₂ hw ↦ funext fun j ↦ by
      simpa [inclP] using congrFun hw (Sum.inl j)
  rw [h_range, LinearMap.finrank_range_of_inj h_inj, Module.finrank_fintype_fun_eq_card,
    Module.finrank_eq_card_basis bP]


end Lib.HilbertGalois.Carayol
