module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma

/-!
# Analytic and fibre-power holomorphy primitives

Proves:
1. `carayol_mobius_analyticAt`: analyticity and non-vanishing derivative of `GL₂⁺(ℝ)` Möbius maps.
2. `carayolCanonTorusIso_analyticAt`: joint analyticity of `carayolCanonTorusIso` on `ℍ × V`.
3. `carayol_holomorphicAt_congr`, `carayol_holomorphicAt_comp_fst`, `carayol_holomorphicAt_comp_proj`.
4. `carayol_fibrePower_holomorphicAt`: holomorphy into a finite fibre power over `Spec R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane Filter Topology
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section AnalyticHelpers

lemma carayol_mobius_analyticAt (M : GL (Fin 2) ℝ) (hM : 0 < M.det.val)
    (z₀ : UpperHalfPlane) :
    let mob : ℂ → ℂ := fun w ↦ ((M.val 0 0 : ℂ) * w + (M.val 0 1 : ℂ)) /
      ((M.val 1 0 : ℂ) * w + (M.val 1 1 : ℂ))
    AnalyticAt ℂ mob (z₀ : ℂ) ∧
    (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∃ hw : 0 < w.im,
      mob w = ((M • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ)) ∧
    ∀ v : ℂ, fderiv ℂ mob (z₀ : ℂ) v = 0 → v = 0 := by
  intro mob
  have hden_ne : (M.val 1 0 : ℂ) * (z₀ : ℂ) + (M.val 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z₀
  have hnum_an : AnalyticAt ℂ (fun w : ℂ ↦ (M.val 0 0 : ℂ) * w + (M.val 0 1 : ℂ)) (z₀ : ℂ) :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hden_an : AnalyticAt ℂ (fun w : ℂ ↦ (M.val 1 0 : ℂ) * w + (M.val 1 1 : ℂ)) (z₀ : ℂ) :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hmob_an : AnalyticAt ℂ mob (z₀ : ℂ) := hnum_an.div hden_an hden_ne
  have h_im : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), 0 < w.im :=
    Complex.continuous_im.continuousAt (Ioi_mem_nhds z₀.im_pos)
  refine ⟨hmob_an, h_im.mono fun w hw ↦
    ⟨hw, by rw [UpperHalfPlane.coe_smul_of_det_pos hM ⟨w, hw⟩]; rfl⟩, fun v hv ↦ ?_⟩
  have hnum_d : HasDerivAt (fun w : ℂ ↦ (M.val 0 0 : ℂ) * w + (M.val 0 1 : ℂ)) (M.val 0 0 : ℂ) (z₀ : ℂ) := by
    simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (M.val 0 0 : ℂ)).add_const (M.val 0 1 : ℂ)
  have hden_d : HasDerivAt (fun w : ℂ ↦ (M.val 1 0 : ℂ) * w + (M.val 1 1 : ℂ)) (M.val 1 0 : ℂ) (z₀ : ℂ) := by
    simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (M.val 1 0 : ℂ)).add_const (M.val 1 1 : ℂ)
  have hmob_d : HasDerivAt mob
      ((M.det.val : ℂ) / ((M.val 1 0 : ℂ) * (z₀ : ℂ) + (M.val 1 1 : ℂ)) ^ 2) (z₀ : ℂ) := by
    have hdet : (M.det.val : ℂ) = (M.val 0 0 : ℂ) * (M.val 1 1 : ℂ) - (M.val 0 1 : ℂ) * (M.val 1 0 : ℂ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; push_cast; ring
    convert hnum_d.div hden_d hden_ne using 1; rw [hdet]; ring
  have hfd : fderiv ℂ mob (z₀ : ℂ) v =
      ((M.det.val : ℂ) / ((M.val 1 0 : ℂ) * (z₀ : ℂ) + (M.val 1 1 : ℂ)) ^ 2) * v := by
    rw [hmob_d.hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring
  rw [hfd] at hv
  exact (mul_eq_zero.mp hv).resolve_left
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne') (pow_ne_zero 2 hden_ne))

private lemma carayolCanonTorusIso_eval {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (W : carayolTangentSpace F) :
    let e₀ := Classical.choice hindef.1
    let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    let fs := carayolFrameShift hindef d (e₀ := e₀) g
    let u := fs.2.2.choose
    let lam : ℂ := (Real.sqrt (carayolSimilScaleVal g) : ℂ) * u
    let w := carayolCanonZ hindef d (e₀ := e₀) g z
    let jw : ℂ := (fs.1.val 1 0 : ℂ) * (w : ℂ) + (fs.1.val 1 1 : ℂ)
    ∀ (τ : InfinitePlace F) (i j : Fin 2),
      carayolCanonTorusIso hindef hindef.1 d g z W τ i j =
        if τ = τ₀ then
          if j = 0 then W τ₀ i 0 * (lam * jw) else W τ₀ i 1 * (star lam * jw)
        else ∑ k : Fin 2, W τ i k * star ((carayolBetaRightMat f τ).val k j) := by
  intro e₀ f fs u lam w jw τ i j
  have hneg : ¬((0 : ℝ) < -1) := by norm_num
  have hfs_eq : (carayolBetaRightMat f τ₀).val = lam • fs.1.val.map (algebraMap ℝ ℂ) :=
    fs.2.2.choose_spec.2
  by_cases hτ : τ = τ₀
  · subst hτ
    have hgw : fs.1 • w = z := by simp [w, carayolCanonZ, fs]
    have hjw_ne : jw ≠ 0 := by simpa [jw, UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero fs.1 w
    have hnum_eq : (fs.1.val 0 0 : ℂ) * (w : ℂ) + (fs.1.val 0 1 : ℂ) = (z : ℂ) * jw := by
      have hz_eq : (z : ℂ) = ((fs.1.val 0 0 : ℂ) * (w : ℂ) + (fs.1.val 0 1 : ℂ)) / jw := by
        rw [← hgw, UpperHalfPlane.coe_smul_of_det_pos fs.2.1 w]; rfl
      rw [hz_eq, div_mul_cancel₀ _ hjw_ne]
    have hnum_st : (fs.1.val 0 0 : ℂ) * starRingEnd ℂ (w : ℂ) + (fs.1.val 0 1 : ℂ) =
        starRingEnd ℂ (z : ℂ) * starRingEnd ℂ jw := by
      have h1 := congrArg (starRingEnd ℂ) hnum_eq
      simpa [jw, map_add, map_mul] using h1
    have hmul_diag : fs.1.val.map (algebraMap ℝ ℂ) * uhpDiagMatrix w =
        uhpDiagMatrix z * Matrix.diagonal ![jw, star jw] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [uhpDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two, hnum_eq, hnum_st, jw, Complex.star_def]
    have hinv_diag : uhpDiagMatrixInv z * uhpDiagMatrix z = 1 := by
      have him_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
      have h2i : (2 * Complex.I * (z.im : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) him_ne
      have hdiff : (z : ℂ) - star (z : ℂ) = 2 * Complex.I * (z.im : ℂ) := by
        rw [Complex.star_def, Complex.sub_conj]; simp only [UpperHalfPlane.coe_im]; push_cast; ring
      ext a b; fin_cases a <;> fin_cases b <;>
        simp only [uhpDiagMatrix, uhpDiagMatrixInv, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one,
          ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one]
      · field_simp [h2i]; linear_combination hdiff
      · ring
      · ring
      · field_simp [h2i]; linear_combination hdiff
    have hprod : uhpDiagMatrixInv z * (carayolBetaRightMat f τ).val * uhpDiagMatrix w =
        Matrix.diagonal ![lam * jw, lam * star jw] := by
      rw [hfs_eq, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, hmul_diag, ← Matrix.mul_assoc,
        hinv_diag, Matrix.one_mul]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hstep : splitTangentInv (-1) z (Matrix.of (W τ)) * (carayolBetaRightMat f τ).val * uhpDiagMatrix w =
        (Matrix.of fun a b ↦ if b = 0 then W τ a 0 else star (W τ a 1)) *
          Matrix.diagonal ![lam * jw, lam * star jw] := by
      simp only [splitTangentInv, hneg, ↓reduceIte, Matrix.mul_assoc, hprod]; rfl
    have hres : carayolCanonTorusIso hindef hindef.1 d g z W τ i j =
        splitTangentFun (-1) w (splitTangentInv (-1) z (Matrix.of (W τ)) * (carayolBetaRightMat f τ).val) i j := by
      change carayolTangentMap τ (fun _ ↦ -1) w (fun τ' ↦ carayolTangentInvMap τ (fun _ ↦ -1) z
        (fun τ'' ↦ Matrix.of (W τ'')) τ' * (carayolBetaRightMat f τ').val) τ i j = _
      simp only [carayolTangentMap, carayolTangentInvMap, ↓reduceIte]
    rw [hres]; simp only [↓reduceIte, splitTangentFun, hneg, hstep]
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hres : carayolCanonTorusIso hindef hindef.1 d g z W τ i j =
        star ((Matrix.of (fun a b ↦ star (W τ a b)) * (carayolBetaRightMat f τ).val) i j) := by
      change carayolTangentMap τ₀ (fun _ ↦ -1) w (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ Matrix.of (W τ'')) τ' * (carayolBetaRightMat f τ').val) τ i j = _
      simp only [carayolTangentMap, carayolTangentInvMap, hτ, hneg, ↓reduceIte]; rfl
    rw [hres]; simp only [hτ, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      star_add, star_mul, star_star]; ring

lemma carayolCanonTorusIso_analyticAt {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane)
    (v₀ : carayolTangentSpace F) :
    AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
      if hw : 0 < p.1.im then carayolCanonTorusIso hindef hindef.1 d g ⟨p.1, hw⟩ p.2 else 0)
      ((z₀ : ℂ), v₀) := by
  let e₀ := Classical.choice hindef.1
  let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let fs := carayolFrameShift hindef d (e₀ := e₀) g
  let u := fs.2.2.choose
  let lam : ℂ := (Real.sqrt (carayolSimilScaleVal g) : ℂ) * u
  have hfs_inv_pos : 0 < (fs.1⁻¹ : GL (Fin 2) ℝ).det.val := by
    simpa [map_inv] using inv_pos.mpr fs.2.1
  obtain ⟨hmob_an, hmob_ev, -⟩ := carayol_mobius_analyticAt fs.1⁻¹ hfs_inv_pos z₀
  let mob : ℂ → ℂ := fun w ↦ (((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 1 : ℂ)) /
    (((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 1 : ℂ))
  let jw : ℂ → ℂ := fun z ↦ (fs.1.val 1 0 : ℂ) * mob z + (fs.1.val 1 1 : ℂ)
  have hjw_an : AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦ jw p.1) ((z₀ : ℂ), v₀) :=
    (analyticAt_const.mul (AnalyticAt.comp (g := mob) (f := fun p : ℂ × carayolTangentSpace F ↦ p.1) hmob_an analyticAt_fst)).add analyticAt_const
  let g_an : ℂ × carayolTangentSpace F → carayolTangentSpace F := fun p τ i j ↦
    if τ = τ₀ then
      if j = 0 then p.2 τ₀ i 0 * (lam * jw p.1) else p.2 τ₀ i 1 * (star lam * jw p.1)
    else ∑ k : Fin 2, p.2 τ i k * star ((carayolBetaRightMat f τ).val k j)
  let eVec (τ : InfinitePlace F) (i j : Fin 2) : carayolTangentSpace F :=
    Pi.single τ (Pi.single i (Pi.single j 1))
  have hg_sum : g_an = ∑ τ : InfinitePlace F, ∑ i : Fin 2, ∑ j : Fin 2,
      ((fun p ↦ g_an p τ i j) • (fun _ ↦ eVec τ i j)) := by
    funext p; ext τ i j
    simp only [Finset.sum_apply, eVec]
    rw [Finset.sum_eq_single τ (fun x _ hx ↦ by simp [hx.symm]) (by simp),
      Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx.symm]) (by simp),
      Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    simp
  have hg_an : AnalyticAt ℂ g_an ((z₀ : ℂ), v₀) := by
    rw [hg_sum]
    refine Finset.analyticAt_sum _ fun τ _ ↦ Finset.analyticAt_sum _ fun i _ ↦
      Finset.analyticAt_sum _ fun j _ ↦ AnalyticAt.smul ?_ analyticAt_const
    have hcoord (τ' : InfinitePlace F) (b : Fin 2) :
        AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦ p.2 τ' i b) ((z₀ : ℂ), v₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) b).comp ((ContinuousLinearMap.proj (R := ℂ) i).comp
        ((ContinuousLinearMap.proj (R := ℂ) τ').comp (ContinuousLinearMap.snd ℂ ℂ (carayolTangentSpace F))))).analyticAt _
    by_cases hτ : τ = τ₀
    · by_cases hj : j = 0
      · convert (hcoord τ₀ 0).mul (analyticAt_const.mul hjw_an) using 1
        funext p; simp only [g_an, hτ, hj, ↓reduceIte]; rfl
      · convert (hcoord τ₀ 1).mul (analyticAt_const.mul hjw_an) using 1
        funext p; simp only [g_an, hτ, hj, ↓reduceIte]; rfl
    · convert Finset.analyticAt_sum (Finset.univ : Finset (Fin 2)) fun k _ ↦
          (hcoord τ k).mul (analyticAt_const (v := star ((carayolBetaRightMat f τ).val k j))) using 1
      funext p; simp only [g_an, hτ, ↓reduceIte, Finset.sum_apply]; rfl
  refine hg_an.congr ((continuousAt_fst.eventually hmob_ev).mono fun p ⟨hw, hmob_eq⟩ ↦ ?_)
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hw)]
  ext τ i j
  rw [carayolCanonTorusIso_eval hindef d g ⟨p.1, hw⟩ p.2 τ i j]
  have hw_eq : (carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩ : ℂ) = mob p.1 := hmob_eq.symm
  simp only [g_an, jw, ← hw_eq]; rfl

end AnalyticHelpers

section HolomorphicWrappers

lemma carayol_holomorphicAt_congr {V : Type} [New.FinComplexSpace V] {X : Scheme}
    {φ ψ : V → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : V}
    (hφ : New.HolomorphicAt φ w₀) (h_eq : φ =ᶠ[nhds w₀] ψ) : New.HolomorphicAt ψ w₀ := by
  intro U f hf hψU
  obtain ⟨hU, hAn⟩ := hφ hf (h_eq.self_of_nhds.symm ▸ hψU)
  exact ⟨(hU.and h_eq).mono fun w ⟨hw, he⟩ ↦ he ▸ hw, hAn.congr (h_eq.mono fun w he ↦ congrArg (f _) he)⟩

lemma carayol_holomorphicAt_comp_fst {W : Type} [New.FinComplexSpace W] {X : Scheme}
    {φ : ℂ → (Spec (CommRingCat.of ℂ) ⟶ X)} {z₀ : ℂ} {w₀ : W}
    (hφ : New.HolomorphicAt φ z₀) :
    New.HolomorphicAt (fun p : ℂ × W ↦ φ p.1) (z₀, w₀) :=
  hφ.comp (g := ContinuousLinearMap.fst ℂ ℂ W) ((ContinuousLinearMap.fst ℂ ℂ W).analyticAt _)

lemma carayol_holomorphicAt_comp_proj {W : Type} [New.FinComplexSpace W] {ν : ℕ} {X : Scheme}
    {φ : ℂ × W → (Spec (CommRingCat.of ℂ) ⟶ X)} {z₀ : ℂ} {m₀ : Fin ν → W} (i : Fin ν)
    (hφ : New.HolomorphicAt φ (z₀, m₀ i)) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → W) ↦ φ (p.1, p.2 i)) (z₀, m₀) := by
  let proj_i : ℂ × (Fin ν → W) →L[ℂ] ℂ × W :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℂ ℂ (Fin ν → W))
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ ℂ (Fin ν → W)))
  exact hφ.comp (g := proj_i) (proj_i.analyticAt _)

/-- Opaque-`X` holomorphy into any scheme `K` isomorphic to a finite fibre power over a projective base. -/
lemma carayol_fibrePower_holomorphicAt {R : Type} [CommRing R]
    {S : Over (Spec (CommRingCat.of R))} {A : Over S.left} {I : Type} [Finite I]
    {K : Over (Spec (CommRingCat.of R))}
    (e : (Over.map S.hom).obj (Limits.piObj fun _ : I ↦ A) ≅ K)
    [IsProper K.hom] [New.Variety.HasProjEmbedding S.hom]
    [New.Variety.HasProjEmbedding ((Over.map S.hom).obj A).hom]
    {V : Type} [New.FinComplexSpace V] {w₀ : V}
    (b : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R))
    (base_pt : V → (Spec (CommRingCat.of ℂ) ⟶ S.left))
    (fib_pt : ∀ (p : V), I → (Over.mk (base_pt p) ⟶ A))
    (hbase_over : ∀ p, base_pt p ≫ S.hom = b)
    (hbase_hol : New.HolomorphicAt base_pt w₀)
    (hfib_hol : ∀ i : I, New.HolomorphicAt (fun p ↦ (fib_pt p i).left) w₀) :
    New.HolomorphicAt (fun p ↦ (Limits.Pi.lift (fib_pt p)).left ≫ e.hom.left) w₀ := by
  let fp_R : Over (Spec (CommRingCat.of R)) := (Over.map S.hom).obj (Limits.piObj fun _ : I ↦ A)
  have _ : IsIso e.hom.left := ⟨e.inv.left,
    by rw [← Over.comp_left, Iso.hom_inv_id]; rfl,
    by rw [← Over.comp_left, Iso.inv_hom_id]; rfl⟩
  have _ : IsProper fp_R.hom := by
    rw [show fp_R.hom = e.hom.left ≫ K.hom from e.hom.w.symm]; infer_instance
  let Z : Option I → Over (Spec (CommRingCat.of R)) := fun o ↦ match o with
    | none => S | some _ => (Over.map S.hom).obj A
  let π : ∀ o : Option I, fp_R ⟶ Z o := fun o ↦ match o with
    | none => Over.homMk (Limits.piObj fun _ : I ↦ A).hom rfl
    | some i => Over.homMk (Limits.Pi.π (fun _ : I ↦ A) i).left (by
        change (Limits.Pi.π (fun _ : I ↦ A) i).left ≫ (A.hom ≫ S.hom) = _
        rw [← Category.assoc, (Limits.Pi.π (fun _ : I ↦ A) i).w]; rfl)
  have _ : ∀ o : Option I, New.Variety.HasProjEmbedding (Z o).hom := fun o ↦ by
    cases o <;> dsimp only [Z] <;> infer_instance
  have hsep : ∀ {C : Over (Spec (CommRingCat.of R))} {x y : C ⟶ fp_R},
      (∀ o : Option I, x ≫ π o = y ≫ π o) → x = y := fun {C} {x y} h ↦ by
    apply Over.OverMorphism.ext
    let x' : Over.mk (y.left ≫ (Limits.piObj fun _ : I ↦ A).hom) ⟶ Limits.piObj fun _ : I ↦ A :=
      Over.homMk x.left (congrArg CommaMorphism.left (h none))
    let y' : Over.mk (y.left ≫ (Limits.piObj fun _ : I ↦ A).hom) ⟶ Limits.piObj fun _ : I ↦ A :=
      Over.homMk y.left rfl
    change x'.left = y'.left
    exact congrArg CommaMorphism.left (Limits.Pi.hom_ext x' y' fun i ↦ Over.OverMorphism.ext (by
      change x.left ≫ (Limits.Pi.π (fun _ : I ↦ A) i).left = y.left ≫ (Limits.Pi.π (fun _ : I ↦ A) i).left
      exact congrArg CommaMorphism.left (h (some i))))
  have hfp : New.HolomorphicAt (fun p ↦ (Limits.Pi.lift (fib_pt p)).left) w₀ := by
    refine New.HasGermAt.of_jointly_mono (b := b) π hsep (fun o ↦ ?_) fun p ↦ ?_
    · cases o with
      | none =>
        refine carayol_holomorphicAt_congr hbase_hol (Filter.Eventually.of_forall fun p ↦ ?_)
        exact (Over.w (Limits.Pi.lift (fib_pt p))).symm
      | some i =>
        refine carayol_holomorphicAt_congr (hfib_hol i) (Filter.Eventually.of_forall fun p ↦ ?_)
        exact (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (fib_pt p) i)).symm
    · change (Limits.Pi.lift (fib_pt p)).left ≫ (Limits.piObj fun _ : I ↦ A).hom ≫ S.hom = b
      rw [← Category.assoc, Over.w]; exact hbase_over p
  exact hfp.comp_hom e.hom.left

end HolomorphicWrappers

end Lib.HilbertGalois.Carayol
