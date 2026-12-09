module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Left `K_Y`-Coset Permutation at Good Split Places

Proves:
1. `carayolHeckeIsogElem_top_comm`: `h_S^{isog} = c_w^2 * carayolSimilS` is central in `G'(𝔸_f)`.
2. `carayolLevelCover_maxCompact_left_perm`: at a good split place `w` (`star w ≠ w`,
   `w.q = (w.below F).q`) where `K_Y = carayolExtraLevelStab` is maximal compact at `{w, star w}`,
   every `k ∈ K_Y` permutes `{h_L^{isog} * K_Y | L : CarayolDim1Subspace (w.below F)}` via a
   bijection `σ` (`(h_{σ L}^{isog})⁻¹ * k * h_L^{isog} ∈ K_Y`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitLeftPerm

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d]
  [IsCMField (cmCompositum F d)]

/-- `h_S^{isog} = carayolHeckeIsogElem ... ⊤` commutes with every element of `G'(𝔸_f)`. -/
theorem carayolHeckeIsogElem_top_comm {p f : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (g : carayolSimilAdelic D d) :
    g * carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v ⊤ =
      carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v ⊤ * g := by
  have hne : (⊤ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) ≠ ⊥ := by
    intro h; have h2 : Module.finrank (New.ResField (w.below F))
        (⊤ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) = 2 := by simp
    rw [h, finrank_bot] at h2; omega
  simp only [carayolHeckeIsogElem, hne, ↓reduceDIte]
  rw [sq, ← mul_assoc, ← mul_assoc, carayolCentralScalar_comm, mul_assoc, carayolCentralScalar_comm,
    mul_assoc, carayolSimilS_comm, ← mul_assoc, ← mul_assoc]

private lemma splitUnitElem_evalAt_self (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSplitUnitElem w hstar x).val.val =
      carayolLocalQuatIncl D d w x.val := by
  let E := cmCompositum F d
  have hs (u : New.FinPlace E) (y : (carayolLocalAlg D E u)ˣ) :
      carayolEvalAtE D E u (carayolSingleAtE D d u y).val = y.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = _; simp)
      (by change (New.singleAdele u y.val.imI) u = _; simp)
      (by change (New.singleAdele u y.val.imJ) u = _; simp)
      (by change (New.singleAdele u y.val.imK) u = _; simp)
  have hne {u₁ u₂ : New.FinPlace E} (h : u₁ ≠ u₂) (y : (carayolLocalAlg D E u₂)ˣ) :
      carayolEvalAtE D E u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [h])
      (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [h])
      (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [h])
      (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [h])
  change carayolEvalAtE D E w (carayolSplitUnitRaw w x).val = _
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hs, hne hstar.symm, mul_one]; rfl

private lemma splitUnitElem_evalAt_ne (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    {w' : New.FinPlace (cmCompositum F d)} (hw : w' ≠ w) (hsw : w' ≠ star w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w' (carayolSplitUnitElem w hstar x).val.val = 1 := by
  let E := cmCompositum F d
  have hne {u₁ u₂ : New.FinPlace E} (h : u₁ ≠ u₂) (y : (carayolLocalAlg D E u₂)ˣ) :
      carayolEvalAtE D E u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [h])
      (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [h])
      (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [h])
      (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [h])
  change carayolEvalAtE D E w' (carayolSplitUnitRaw w x).val = 1
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne hw, hne hsw, mul_one]

private lemma transposeGL_mem_localIntGL' {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)
    (g : GL (Fin 2) (New.LocField w)) :
    New.transposeGL g ∈ New.localIntGL (Fin 2) w ↔ g ∈ New.localIntGL (Fin 2) w := by
  simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
    show (New.transposeGL g)⁻¹ = New.transposeGL g⁻¹ from Units.ext rfl]
  exact and_congr forall_comm forall_comm

private lemma locMap_basicCosetRep_mem_and_ker (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q) (L : CarayolDim1Subspace (w.below F)) :
    let ι := carayolLocFieldIncl d w
    let M : GL (Fin 2) (New.LocField w) := Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L.1)
    M ∈ New.basicDoubleCoset (Fin 2) w 1 ∧
      New.residueKer M.val = (carayolSplitDim1Equiv w hw_q L).1 := by
  let v := w.below F; let ι := carayolLocFieldIncl d w
  let M : GL (Fin 2) (New.LocField w) := Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L.1)
  have hv_iso (x : New.LocField v) : Valued.v (ι x) = Valued.v x := v_carayolLocFieldIncl_of_isSplit hstar x
  have hB : New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
      (New.basicCosetRep_mem_basicDoubleCoset L.1)
  have hM_mem : M ∈ New.basicDoubleCoset (Fin 2) w 1 := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · change Valued.v (ι ((New.basicCosetRep L.1).val i j)) ≤ 1
      rw [hv_iso]; exact hB.1 i j
    · change Valued.v (ι ((New.basicCosetRep L.1)⁻¹.val i j)) ≤ WithZero.exp 1
      rw [hv_iso]; exact hB.2.1 i j
    · have hdet : M.val.det = ι (New.basicCosetRep L.1).val.det := (RingHom.map_det ι _).symm
      rw [hdet, hv_iso]; exact hB.2.2
  have hres_comm (x : New.LocField v) (hx : Valued.v x ≤ 1) :
      New.residueOrZero (ι x) = carayolSplitResEquiv w hw_q (New.residueOrZero x) := by
    have hO (a : 𝓞 F) :
        IsLocalRing.residue (New.LocInt w) ⟨ι (algebraMap F (New.LocField v) (a : F)),
          by rw [New.mem_LocInt, hv_iso, New.v_algebraMap_eq_intValuation]; exact v.intValuation_le_one a⟩ =
        carayolSplitResEquiv w hw_q (algebraMap (𝓞 F) (New.ResField v) a) := by
      have h1 : ι (algebraMap F (New.LocField v) (a : F)) =
          (algebraMap (𝓞 (cmCompositum F d)) (New.LocInt w) (RingOfIntegers.mapRingHom (algebraMap F _) a)).val := by
        simpa [ι] using carayolLocFieldIncl_algebraMap d w (a : F)
      have h2 : IsLocalRing.residue (New.LocInt w) ⟨ι (algebraMap F (New.LocField v) (a : F)),
            by rw [New.mem_LocInt, hv_iso, New.v_algebraMap_eq_intValuation]; exact v.intValuation_le_one a⟩ =
          algebraMap (𝓞 (cmCompositum F d)) (New.ResField w) (RingOfIntegers.mapRingHom (algebraMap F _) a) :=
        congrArg (IsLocalRing.residue (New.LocInt w)) (Subtype.ext h1)
      rw [h2]
      let e₀ := RingHom.quotientKerEquivOfSurjective (New.algebraMap_ResField_surjective v)
      let ψ₀ : 𝓞 F →+* New.ResField w :=
        (algebraMap (𝓞 (cmCompositum F d)) (New.ResField w)).comp (RingOfIntegers.mapRingHom (algebraMap F _))
      have hker : ∀ b ∈ RingHom.ker (algebraMap (𝓞 F) (New.ResField v)), ψ₀ b = 0 := fun b hb ↦ by
        rw [RingHom.mem_ker, New.algebraMap_ResField_eq_zero, New.FinPlace.mem_comap] at hb
        exact New.algebraMap_ResField_eq_zero.mpr hb
      change _ = Ideal.Quotient.lift (RingHom.ker (algebraMap (𝓞 F) (New.ResField v))) ψ₀ hker
        (e₀.symm (e₀ (Ideal.Quotient.mk _ a)))
      rw [e₀.symm_apply_apply]; rfl
    have hxv : New.residueOrZero x = IsLocalRing.residue (New.LocInt v) ⟨x, New.mem_LocInt.mpr hx⟩ := by
      simp [New.residueOrZero, hx]
    have hxw : New.residueOrZero (ι x) =
        IsLocalRing.residue (New.LocInt w) ⟨ι x, New.mem_LocInt.mpr (by rw [hv_iso]; exact hx)⟩ := by
      simp [New.residueOrZero, hv_iso, hx]
    obtain ⟨a, ha⟩ := New.algebraMap_ResField_surjective v (IsLocalRing.residue (New.LocInt v) ⟨x, New.mem_LocInt.mpr hx⟩)
    have ha_v : Valued.v (algebraMap F (New.LocField v) (a : F)) ≤ 1 := by
      rw [New.v_algebraMap_eq_intValuation]; exact v.intValuation_le_one a
    have hdiff_v : Valued.v (x - algebraMap F (New.LocField v) (a : F)) < 1 := by
      have hle : Valued.v (x - algebraMap F (New.LocField v) (a : F)) ≤ 1 :=
        New.mem_LocInt.mp (sub_mem (New.mem_LocInt.mpr hx) (New.mem_LocInt.mpr ha_v))
      rw [← New.residueOrZero_eq_zero_iff_lt hle]
      have hsub : New.residueOrZero (x - algebraMap F (New.LocField v) (a : F)) =
          IsLocalRing.residue (New.LocInt v) (⟨x, New.mem_LocInt.mpr hx⟩ -
            ⟨algebraMap F (New.LocField v) (a : F), New.mem_LocInt.mpr ha_v⟩) :=
        New.residueOrZero_coe ((⟨x, New.mem_LocInt.mpr hx⟩ : New.LocInt v) -
          ⟨algebraMap F (New.LocField v) (a : F), New.mem_LocInt.mpr ha_v⟩)
      rw [hsub, map_sub, ← ha]; exact sub_self _
    have hdiff_w : IsLocalRing.residue (New.LocInt w) ⟨ι x, New.mem_LocInt.mpr (by rw [hv_iso]; exact hx)⟩ -
        IsLocalRing.residue (New.LocInt w) ⟨ι (algebraMap F (New.LocField v) (a : F)),
          New.mem_LocInt.mpr (by rw [hv_iso]; exact ha_v)⟩ = 0 := by
      rw [← map_sub, ← New.residueOrZero_coe]
      have hle : Valued.v (ι x - ι (algebraMap F (New.LocField v) (a : F))) ≤ 1 := by
        rw [← map_sub, hv_iso]; exact hdiff_v.le
      change New.residueOrZero (ι x - ι (algebraMap F (New.LocField v) (a : F))) = 0
      rw [New.residueOrZero_eq_zero_iff_lt hle, ← map_sub, hv_iso]; exact hdiff_v
    rw [hxv, hxw, sub_eq_zero.mp hdiff_w, hO a, ha]
  refine ⟨hM_mem, Submodule.ext fun y ↦ ?_⟩
  let e := carayolSplitResEquiv w hw_q
  change y ∈ New.residueKer M.val ↔ (fun k ↦ e.symm (y k)) ∈ L.1
  rw [← New.residueKer_basicCosetRep L.1]
  simp only [New.residueKer, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  constructor
  · intro hy i
    apply e.injective; rw [map_zero, ← hy i]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, e.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact (hres_comm _ (hB.1 i j)).symm
  · intro hy i
    have h0 := congrArg e (hy i)
    rw [map_zero] at h0; rw [← h0]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, e.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact hres_comm _ (hB.1 i j)

/-- **Left `K_Y`-coset permutation at a good split place**: if `K_Y = carayolExtraLevelStab` is
maximal compact at `{w, star w}`, every `k ∈ K_Y` permutes `{h_L^{isog} * K_Y}` via a bijection
`σ : CarayolDim1Subspace (w.below F) ≃ CarayolDim1Subspace (w.below F)`. -/
theorem carayolLevelCover_maxCompact_left_perm {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} {b_Q : ℕ → ℤ} {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {p f : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hK_in : ∀ u : carayolSimilAdelic D d,
      carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w → w' ≠ star w →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w u.val.val ∈ localCarayolOrder 𝒪 d w →
      carayolEvalAtE D (cmCompositum F d) w (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) w k.val.val ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w)
    (k : carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a) :
    ∃ σ : CarayolDim1Subspace (w.below F) ≃ CarayolDim1Subspace (w.below F),
      ∀ L : CarayolDim1Subspace (w.below F),
        (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v (σ L).1)⁻¹ * k.1 *
          carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v L.1 ∈
          carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a := by
  let E := cmCompositum F d; let v := w.below F
  let K_Y := carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a
  let hL (L : CarayolDim1Subspace v) := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v L.1
  have hL_eq (L : CarayolDim1Subspace v) :
      hL L = carayolCentralScalar D (f := f) hp hdvd hcop * carayolSimilCosetElem w hstar φ_v L := by
    have hne0 : L.1 ≠ ⊥ := fun h ↦ by have := L.2; rw [h, finrank_bot] at this; omega
    have hne2 : L.1 ≠ ⊤ := fun h ↦ by have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    simp [hL, carayolHeckeIsogElem, hne0, hne2]
  let ψ := carayolSplitMatIso (F := F) (D := D) d w φ_v
  let ι := carayolLocFieldIncl d w
  let eW : carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w) :=
    (Units.map ψ.toMonoidHom).comp ((Units.map (carayolEvalAtE D E w).toMonoidHom).comp (Subgroup.subtype _))
  have heW_val (u : carayolSimilAdelic D d) : (eW u).val = ψ (carayolEvalAtE D E w u.val.val) := rfl
  have heW_cos (L : CarayolDim1Subspace v) :
      eW (carayolSimilCosetElem w hstar φ_v L) =
        New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L.1)) := by
    apply Units.ext; rw [heW_val, carayolSimilCosetElem, splitUnitElem_evalAt_self w hstar]
    change ψ (carayolLocalQuatIncl D d w (φ_v.symm (New.transposeGL (New.basicCosetRep L.1)).val)) = _
    rw [carayolSplitMatIso_localQuatIncl, φ_v.apply_symm_apply]
    ext i j; simp [New.transposeGL, ι]
  have hMk_mem : eW k.1 ∈ New.localIntGL (Fin 2) w := by
    rw [New.localIntGL, New.mem_intGL]
    exact ⟨fun i j ↦ New.mem_LocInt.mp ((hφ_w _).mp (hK_out k.1 k.2).1 i j),
      fun i j ↦ New.mem_LocInt.mp ((hφ_w _).mp (hK_out k.1 k.2).2 i j)⟩
  let X (L : CarayolDim1Subspace v) : GL (Fin 2) (New.LocField w) :=
    eW k.1 * New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L.1))
  have hX_mem (L : CarayolDim1Subspace v) : X L ∈ New.basicDoubleCoset (Fin 2) w 1 := by
    have h1 := New.transposeGL_mem_basicDoubleCoset.mpr (locMap_basicCosetRep_mem_and_ker w hstar hw_q L).1
    simpa [X] using New.mul_mul_mem_basicDoubleCoset h1 hMk_mem (New.localIntGL (Fin 2) w).one_mem
  let f_map (L : CarayolDim1Subspace v) : CarayolDim1Subspace v :=
    (carayolSplitDim1Equiv w hw_q).symm
      ⟨New.residueKer (New.transposeGL (X L)).val,
        New.finrank_residueKer (New.transposeGL_mem_basicDoubleCoset.mpr (hX_mem L))⟩
  have hsc_one : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
    mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
      (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
  have hsc_u (y : (D.atFinPlace v)ˣ) : carayolSimilScaleVal (carayolSplitUnitElem w hstar y) = 1 := by
    have h1 := (carayolSplitUnitElem w hstar y).property.choose_spec.choose_spec.2
    have h2 : (carayolSplitUnitElem w hstar y).val.val * carayolStarAdelic (carayolSplitUnitElem w hstar y).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((1 : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      rw [carayolSplitUnitElem, carayolSplitUnitRaw_mul_star w hstar y]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolCMInclAdelic]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) one_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h1.symm.trans h2)))
  have hf_mem (L : CarayolDim1Subspace v) : (hL (f_map L))⁻¹ * k.1 * hL L ∈ K_Y := by
    let L' := f_map L
    have hcan : (hL L')⁻¹ * k.1 * hL L =
        (carayolSimilCosetElem w hstar φ_v L')⁻¹ * k.1 * carayolSimilCosetElem w hstar φ_v L := by
      let c := carayolCentralScalar D (f := f) hp hdvd hcop
      have hc : k.1 * c = c * k.1 := carayolCentralScalar_comm D (f := f) hp hdvd hcop k.1
      rw [hL_eq L', hL_eq L, mul_inv_rev]
      calc (carayolSimilCosetElem w hstar φ_v L')⁻¹ * c⁻¹ * k.1 * (c * carayolSimilCosetElem w hstar φ_v L)
          = (carayolSimilCosetElem w hstar φ_v L')⁻¹ * (c⁻¹ * (k.1 * c)) * carayolSimilCosetElem w hstar φ_v L := by
            simp only [mul_assoc]
        _ = (carayolSimilCosetElem w hstar φ_v L')⁻¹ * k.1 * carayolSimilCosetElem w hstar φ_v L := by
            rw [hc, ← mul_assoc c⁻¹, inv_mul_cancel, one_mul]
    rw [hcan]
    have hsc : carayolSimilScaleVal ((carayolSimilCosetElem w hstar φ_v L')⁻¹ * k.1 *
        carayolSimilCosetElem w hstar φ_v L) = 1 := by
      have hsc_inv : carayolSimilScaleVal (carayolSimilCosetElem w hstar φ_v L')⁻¹ = 1 := by
        have hm := carayolSimilScaleVal_mul (carayolSimilCosetElem w hstar φ_v L')⁻¹ (carayolSimilCosetElem w hstar φ_v L')
        rw [inv_mul_cancel, hsc_one, carayolSimilCosetElem, hsc_u, mul_one] at hm; exact hm.symm
      rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, hsc_inv, k.2.1.1, carayolSimilCosetElem, hsc_u]; ring
    let U_el := (carayolSimilCosetElem w hstar φ_v L')⁻¹ * k.1 * carayolSimilCosetElem w hstar φ_v L
    have heW_U : eW U_el = (New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L'.1)))⁻¹ * X L := by
      simp only [U_el, map_mul, map_inv, heW_cos, X, mul_assoc]
    have hU_mem : eW U_el ∈ New.localIntGL (Fin 2) w := by
      rw [heW_U]
      have htr : (New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L'.1)))⁻¹ * X L =
          New.transposeGL (New.transposeGL (X L) *
            (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L'.1))⁻¹) := by
        apply Units.ext; simp [New.transposeGL, Matrix.transpose_mul]
      rw [htr, transposeGL_mem_localIntGL']
      have hY_mem := New.transposeGL_mem_basicDoubleCoset.mpr (hX_mem L)
      obtain ⟨hB'_mem, hB'_ker⟩ := locMap_basicCosetRep_mem_and_ker w hstar hw_q L'
      rw [New.mul_inv_mem_localIntGL_iff hY_mem hB'_mem, hB'_ker]
      exact (congrArg Subtype.val ((carayolSplitDim1Equiv w hw_q).apply_symm_apply
        ⟨New.residueKer (New.transposeGL (X L)).val,
          New.finrank_residueKer (New.transposeGL_mem_basicDoubleCoset.mpr (hX_mem L))⟩)).symm
    refine hK_in U_el hsc (fun w' hw' hsw' ↦ ⟨k.1, k.2, ?_⟩) ?_ ?_
    · simp only [U_el, Subgroup.coe_mul, Units.val_mul, map_mul]
      have h1 : carayolEvalAtE D E w' (carayolSimilCosetElem w hstar φ_v L).val.val = 1 :=
        splitUnitElem_evalAt_ne w hstar hw' hsw' _
      have h2 : carayolEvalAtE D E w' ((carayolSimilCosetElem w hstar φ_v L')⁻¹ : _).val.val = 1 := by
        have hm := congrArg (carayolEvalAtE D E w') (show ((carayolSimilCosetElem w hstar φ_v L')⁻¹ : _).val.val *
          (carayolSimilCosetElem w hstar φ_v L').val.val = 1 from by rw [← Units.val_mul]; simp)
        have h1' : carayolEvalAtE D E w' (carayolSimilCosetElem w hstar φ_v L').val.val = 1 :=
          splitUnitElem_evalAt_ne w hstar hw' hsw' _
        rw [map_mul, map_one, h1', mul_one] at hm; exact hm
      rw [h1, h2, one_mul, mul_one]
    · exact (hφ_w _).mpr fun i j ↦ New.mem_LocInt.mpr ((New.mem_intGL.mp hU_mem).1 i j)
    · exact (hφ_w _).mpr fun i j ↦ New.mem_LocInt.mpr ((New.mem_intGL.mp hU_mem).2 i j)
  have hf_inj : Function.Injective f_map := fun L₁ L₂ hfeq ↦ by
    have hK_diff : (hL L₁)⁻¹ * hL L₂ ∈ K_Y := by
      have hm : ((hL (f_map L₁))⁻¹ * k.1 * hL L₁)⁻¹ * ((hL (f_map L₂))⁻¹ * k.1 * hL L₂) = (hL L₁)⁻¹ * hL L₂ := by
        rw [hfeq]; group
      rw [← hm]; exact K_Y.mul_mem (K_Y.inv_mem (hf_mem L₁)) (hf_mem L₂)
    have hcan : (hL L₁)⁻¹ * hL L₂ =
        (carayolSimilCosetElem w hstar φ_v L₁)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂ := by
      rw [hL_eq L₁, hL_eq L₂, mul_inv_rev, mul_assoc, ← mul_assoc (carayolCentralScalar D (f := f) hp hdvd hcop)⁻¹,
        inv_mul_cancel, one_mul]
    rw [hcan] at hK_diff
    have hU : eW ((carayolSimilCosetElem w hstar φ_v L₁)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂) ∈
        New.localIntGL (Fin 2) w := by
      rw [New.localIntGL, New.mem_intGL]
      exact ⟨fun i j ↦ New.mem_LocInt.mp ((hφ_w _).mp (hK_out _ hK_diff).1 i j),
        fun i j ↦ New.mem_LocInt.mp ((hφ_w _).mp (hK_out _ hK_diff).2 i j)⟩
    rw [map_mul, map_inv, heW_cos, heW_cos,
      show (New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L₁.1)))⁻¹ *
          New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L₂.1)) =
        New.transposeGL (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L₂.1) *
          (Units.map (RingHom.mapMatrix ι).toMonoidHom (New.basicCosetRep L₁.1))⁻¹) from by
        apply Units.ext; simp [New.transposeGL, Matrix.transpose_mul],
      transposeGL_mem_localIntGL'] at hU
    obtain ⟨hB₁, hK₁⟩ := locMap_basicCosetRep_mem_and_ker w hstar hw_q L₁
    obtain ⟨hB₂, hK₂⟩ := locMap_basicCosetRep_mem_and_ker w hstar hw_q L₂
    rw [New.mul_inv_mem_localIntGL_iff hB₂ hB₁, hK₁, hK₂] at hU
    exact (carayolSplitDim1Equiv w hw_q).injective (Subtype.ext hU.symm)
  exact ⟨Equiv.ofBijective f_map (Finite.injective_iff_bijective.mp hf_inj), hf_mem⟩

end SplitLeftPerm

end Lib.HilbertGalois.Carayol
