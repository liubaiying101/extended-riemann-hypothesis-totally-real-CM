module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux10
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux9
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux

/-!
# Carayol CM Realization Helpers (Part 11): Universal-`φ` Eigenform Shift

1. `indefQuatHeckeT_eq_of_isMaximalCompactAt`: under `K ≤ K_big`, `IsMaximalCompactAt D K v φ₁`,
   `IsMaximalCompactAt D K_big v φ₂`, and `K_big`-invariance, `indefQuatHeckeT D v φ₁ K f =
   indefQuatHeckeT D v φ₂ K_big f` and `D.diagAtPlace v φ₁ ϖ ϖ = D.diagAtPlace v φ₂ ϖ ϖ`.
2. `exists_shifted_eigenform_all_phi`: upgrades `exists_shifted_eigenform_data` by intersecting `K'`
   with a congruence subgroup at `S`, ruling out `IsMaximalCompactAt` on `S` and establishing
   `a_T`, `a_S` for **all** `(v, φ_v)` satisfying `IsMaximalCompactAt D K'' v φ_v`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section UniversalPhiShift

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuatUnit_self' (D : QuatAlg F) (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v x) = x := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
    (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
    (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
    (by change New.singleAdele v x.val.imK v = x.val.imK; simp)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma transposeGL_mem_localIntGL' (v : New.FinPlace F) (g : GL (Fin 2) (New.LocField v)) :
    New.transposeGL g ∈ New.localIntGL (Fin 2) v ↔ g ∈ New.localIntGL (Fin 2) v := by
  simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply]
  exact and_congr forall_comm forall_comm

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolCosetElem_of_dim1' (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (L : CarayolDim1Subspace v) :
    carayolCosetElem D v φ_v L.1 = D.singleQuatUnit v
      (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))) := by
  have hbot : L.1 ≠ ⊥ := fun h ↦ by have h0 := L.2; rw [h, finrank_bot] at h0; exact absurd h0 (by decide)
  have htop : L.1 ≠ ⊤ := fun h ↦ by
    have h2 := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at h2; omega
  simp [carayolCosetElem, hbot, htop]

omit [IsTotallyReal F] [Algebra F New.Ω] in
theorem indefQuatHeckeT_eq_of_isMaximalCompactAt (D : QuatAlg F) (v : New.FinPlace F)
    (φ₁ φ₂ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {K K_big : Subgroup D.QuatAdelic} (hsub : K ≤ K_big)
    (hmax₁ : IsMaximalCompactAt D K v φ₁) (hmax₂ : IsMaximalCompactAt D K_big v φ₂)
    {τ₀ : InfinitePlace F} {w : QuatWeight F} {f : IndefQuatFn D τ₀ w}
    (hfK : ∀ u ∈ K_big, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f z (g * u) = f z g) :
    indefQuatHeckeT D v φ₁ K f = indefQuatHeckeT D v φ₂ K_big f ∧
      D.diagAtPlace v φ₁ (New.uniformizer v) (New.uniformizer v) =
        D.diagAtPlace v φ₂ (New.uniformizer v) (New.uniformizer v) := by
  classical
  refine ⟨?_, ?_⟩
  · let ψ : Matrix (Fin 2) (Fin 2) (New.LocField v) ≃ₐ[New.LocField v]
        Matrix (Fin 2) (Fin 2) (New.LocField v) := φ₁.symm.trans φ₂
    obtain ⟨P, hP⟩ := algEquiv_mat_two_inner ψ
    have hconj : ∀ g : GL (Fin 2) (New.LocInt v),
        P.val * (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val * P⁻¹.val ∈
          Set.range (fun h : GL (Fin 2) (New.LocInt v) ↦
            (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype h).val) := fun g ↦ by
      have hgK : D.singleQuatUnit v (Units.map φ₁.symm.toMonoidHom
          (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g)) ∈ K_big := hsub (hmax₁.1 g)
      obtain ⟨h₀, hh₀⟩ := hmax₂.2 _ hgK
      refine ⟨h₀, ?_⟩
      have h1 := congrArg Units.val hh₀
      rw [evalAt_singleQuatUnit_self'] at h1
      change (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype h₀).val =
        ψ (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype g).val at h1
      rw [← hP _]; exact h1
    obtain ⟨c, U, hP_eq⟩ := intGL_conj_subset_intGL v P hconj
    let U_loc : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.map (New.LocInt v).subtype U
    have hU_mem : U_loc ∈ New.localIntGL (Fin 2) v := ⟨U, rfl⟩
    have hconj_U (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
        φ₂ (φ₁.symm M) = U_loc.val * M * U_loc⁻¹.val := by
      have hU_inv : U_loc⁻¹.val = c.val • P⁻¹.val := by
        have hm1 : (c.val • P⁻¹.val) * U_loc.val = 1 := by
          have hp : U_loc.val = c⁻¹.val • P.val := by
            rw [hP_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          rw [hp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [← one_mul U_loc⁻¹.val, ← hm1, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.mul_one]
      have hU_val : U_loc.val = c⁻¹.val • P.val := by
        rw [hP_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      change ψ M = _
      rw [hP M, hU_val, hU_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    have hsym_U (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
        φ₁.symm M = φ₂.symm (U_loc.val * M * U_loc⁻¹.val) := by
      rw [← hconj_U M, φ₂.symm_apply_apply]
    have hdiag_mem : TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] ∈
        New.basicDoubleCoset (Fin 2) v 1 := by
      have heq : TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] =
          New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then New.uniformizer v else 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [heq]
      simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v) ({0} : Finset (Fin 2))
    have hrep_dim1 (L : CarayolDim1Subspace v) :
        New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
      Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
        (New.basicCosetRep_mem_basicDoubleCoset L.1)
    let X' (L : CarayolDim1Subspace v) : GL (Fin 2) (New.LocField v) :=
      U_loc * New.transposeGL (New.basicCosetRep L.1) * U_loc⁻¹
    have hX' (L : CarayolDim1Subspace v) : X' L ∈ New.basicDoubleCoset (Fin 2) v 1 :=
      New.mul_mul_mem_basicDoubleCoset (New.transposeGL_mem_basicDoubleCoset.mpr (hrep_dim1 L))
        hU_mem ((New.localIntGL (Fin 2) v).inv_mem hU_mem)
    let Y (L : CarayolDim1Subspace v) := New.transposeGL (X' L)
    have hY (L : CarayolDim1Subspace v) : Y L ∈ New.basicDoubleCoset (Fin 2) v 1 :=
      New.transposeGL_mem_basicDoubleCoset.mpr (hX' L)
    let ψ_L (L : CarayolDim1Subspace v) : CarayolDim1Subspace v :=
      ⟨New.residueKer (Y L).val, New.finrank_residueKer (hY L)⟩
    have hmem_Kbig (L : CarayolDim1Subspace v) :
        (carayolCosetElem D v φ₂ (ψ_L L).1)⁻¹ * carayolCosetElem D v φ₁ L.1 ∈ K_big := by
      have h1 : carayolCosetElem D v φ₁ L.1 =
          D.singleQuatUnit v (Units.map φ₂.symm.toMonoidHom (X' L)) := by
        rw [carayolCosetElem_of_dim1' D v φ₁ L]
        congr 1; apply Units.ext
        exact hsym_U (New.transposeGL (New.basicCosetRep L.1)).val
      have hdiff : (carayolCosetElem D v φ₂ (ψ_L L).1)⁻¹ * carayolCosetElem D v φ₁ L.1 =
          D.singleQuatUnit v (Units.map φ₂.symm.toMonoidHom
            (New.transposeGL (Y L * (New.basicCosetRep (ψ_L L).1)⁻¹))) := by
        rw [h1, carayolCosetElem_of_dim1' D v φ₂ (ψ_L L), ← map_inv, ← map_mul, ← map_inv, ← map_mul]
        congr 2; apply Units.ext; ext i j; simp [Y, New.transposeGL]
      rw [hdiff]
      have h_int : New.transposeGL (Y L * (New.basicCosetRep (ψ_L L).1)⁻¹) ∈
          New.localIntGL (Fin 2) v := by
        rw [transposeGL_mem_localIntGL', New.mul_inv_mem_localIntGL_iff (hY L) (hrep_dim1 (ψ_L L))]
        exact (New.residueKer_basicCosetRep (ψ_L L).1).symm
      obtain ⟨M₀, hM₀⟩ := h_int
      have hh := hmax₂.1 M₀
      change D.singleQuatUnit v (Units.map φ₂.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M₀)) ∈ K_big at hh
      rwa [← hM₀]
    have hψ_inj : Function.Injective ψ_L := fun L₁ L₂ h ↦ by
      have hk1 := hmem_Kbig L₁
      have hk2 := hmem_Kbig L₂
      have h12 : (carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1 ∈ K_big := by
        have heq : (carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1 =
            ((carayolCosetElem D v φ₂ (ψ_L L₁).1)⁻¹ * carayolCosetElem D v φ₁ L₁.1)⁻¹ *
              ((carayolCosetElem D v φ₂ (ψ_L L₂).1)⁻¹ * carayolCosetElem D v φ₁ L₂.1) := by
          rw [h]; group
        rw [heq]; exact K_big.mul_mem (K_big.inv_mem hk1) hk2
      have hm2 : Units.map φ₂.toMonoidHom
          (D.evalAt v ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)) ∈
          New.localIntGL (Fin 2) v := hmax₂.2 _ h12
      have hm1 : Units.map φ₁.toMonoidHom
          (D.evalAt v ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)) ∈
          New.localIntGL (Fin 2) v := by
        have heq : Units.map φ₁.toMonoidHom
            (D.evalAt v ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)) =
            U_loc⁻¹ * Units.map φ₂.toMonoidHom
              (D.evalAt v ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)) *
              U_loc := by
          apply Units.ext
          have hc := hconj_U (φ₁ (D.evalAt v
            ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)).val)
          rw [φ₁.symm_apply_apply] at hc
          change φ₁ (D.evalAt v
            ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)).val =
            U_loc⁻¹.val * φ₂ (D.evalAt v
              ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)).val * U_loc.val
          rw [hc]
          simp only [Matrix.mul_assoc]
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
            ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rw [heq]
        exact (New.localIntGL (Fin 2) v).mul_mem
          ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).inv_mem hU_mem) hm2)
          hU_mem
      have hev : Units.map φ₁.toMonoidHom
          (D.evalAt v ((carayolCosetElem D v φ₁ L₁.1)⁻¹ * carayolCosetElem D v φ₁ L₂.1)) =
          New.transposeGL (New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹) := by
        rw [carayolCosetElem_of_dim1' D v φ₁ L₁, carayolCosetElem_of_dim1' D v φ₁ L₂,
          map_mul, map_inv, evalAt_singleQuatUnit_self', evalAt_singleQuatUnit_self']
        apply Units.ext; ext i j
        simp [New.transposeGL]
      rw [hev, transposeGL_mem_localIntGL',
        New.mul_inv_mem_localIntGL_iff (hrep_dim1 L₂) (hrep_dim1 L₁),
        New.residueKer_basicCosetRep, New.residueKer_basicCosetRep] at hm1
      exact Subtype.ext hm1.symm
    have hψ_bij : Function.Bijective ψ_L :=
      (Fintype.bijective_iff_injective_and_card ψ_L).mpr ⟨hψ_inj, rfl⟩
    ext z g i
    rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ₁ hmax₁ f (fun u hu ↦ hfK u (hsub hu)),
      indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ₂ hmax₂ f hfK,
      Finset.sum_apply, Finset.sum_apply]
    refine Fintype.sum_bijective ψ_L hψ_bij _ _ fun L ↦ ?_
    have hk := hmem_Kbig L
    have heq : carayolCosetElem D v φ₁ L.1 =
        carayolCosetElem D v φ₂ (ψ_L L).1 *
          ((carayolCosetElem D v φ₂ (ψ_L L).1)⁻¹ * carayolCosetElem D v φ₁ L.1) := by group
    change f z (g * carayolCosetElem D v φ₁ L.1) i =
      f z (g * carayolCosetElem D v φ₂ (ψ_L L).1) i
    rw [heq, ← mul_assoc, hfK _ hk]
  · unfold QuatAlg.diagAtPlace
    congr 1
    apply Units.ext
    have hdiag (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
        φ.symm (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]).val =
          algebraMap (New.LocField v) (D.atFinPlace v) (New.uniformizer v).val := by
      rw [show (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]).val =
          algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v))
            (New.uniformizer v).val from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal],
        AlgEquiv.commutes]
    exact (hdiag φ₁).trans (hdiag φ₂).symm

/-- Congruence subgroup of `D.QuatAdelic` trivial mod `v.q` inside `D.localOrder 𝒪 v` at `v ∈ S`. -/
def congrS_subgroup (D : QuatAlg F) (𝒪 : D.QuatOrder) (S : Finset (New.FinPlace F)) :
    Subgroup D.QuatAdelic where
  carrier := { q | ∀ v ∈ S,
    (∃ y ∈ D.localOrder 𝒪 v, (D.evalAt v q).val = 1 + (v.q : ℤ) • y) ∧
    (∃ y' ∈ D.localOrder 𝒪 v, (D.evalAt v q⁻¹).val = 1 + (v.q : ℤ) • y') }
  one_mem' _ _ := ⟨⟨0, (D.localOrder 𝒪 _).zero_mem, by simp⟩,
    ⟨0, (D.localOrder 𝒪 _).zero_mem, by simp⟩⟩
  mul_mem' {a b} ha hb v hv := by
    obtain ⟨⟨y₁, hy₁, ha1⟩, ⟨y₁', hy₁', ha2⟩⟩ := ha v hv
    obtain ⟨⟨y₂, hy₂, hb1⟩, ⟨y₂', hy₂', hb2⟩⟩ := hb v hv
    refine ⟨⟨y₁ + y₂ + (v.q : ℤ) • (y₁ * y₂), ?_, ?_⟩,
      ⟨y₂' + y₁' + (v.q : ℤ) • (y₂' * y₁'), ?_, ?_⟩⟩
    · exact (D.localOrder 𝒪 v).add_mem ((D.localOrder 𝒪 v).add_mem hy₁ hy₂)
        ((D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem ((D.localOrder 𝒪 v).mul_mem hy₁ hy₂) _)
    · rw [map_mul, Units.val_mul, ha1, hb1, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm]
      simp only [smul_add, smul_smul]; abel
    · exact (D.localOrder 𝒪 v).add_mem ((D.localOrder 𝒪 v).add_mem hy₂' hy₁')
        ((D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem ((D.localOrder 𝒪 v).mul_mem hy₂' hy₁') _)
    · rw [_root_.mul_inv_rev, map_mul, Units.val_mul, hb2, ha2, add_mul, mul_add, mul_add, one_mul,
        one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      simp only [smul_add, smul_smul]; abel
  inv_mem' {a} ha v hv := by
    obtain ⟨h1, h2⟩ := ha v hv
    exact ⟨h2, by simpa using h1⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma isOpen_congrS_subgroup (D : QuatAlg F) (𝒪 : D.QuatOrder) (S : Finset (New.FinPlace F)) :
    IsOpen (congrS_subgroup D 𝒪 S : Set D.QuatAdelic) := by
  classical
  let m : ℕ := ∏ v ∈ S, v.q
  have hm_ne : m ≠ 0 := (Finset.prod_pos fun v _ ↦ v.q_pos).ne'
  let U : Subgroup D.QuatAdelic := quatAdelicCongr D 𝒪 m
  have hU_open : IsOpen (U : Set D.QuatAdelic) := isOpen_quatAdelicCongr D 𝒪 hm_ne
  have hU_le : U ≤ congrS_subgroup D 𝒪 S := fun q ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ v hv ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun u : New.FinPlace F ↦ u.q) hv
    have hm_eq : (m : ℤ) = (v.q : ℤ) * (k : ℤ) := by exact_mod_cast hk
    refine ⟨⟨(k : ℤ) • quatMap (New.evalAt v) y,
        (D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem (hy v) _, ?_⟩,
      ⟨(k : ℤ) • quatMap (New.evalAt v) y',
        (D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem (hy' v) _, ?_⟩⟩
    · change quatMap (New.evalAt v) q.val = _
      rw [hy_eq, map_add, map_one, map_zsmul, hm_eq, mul_smul]; rfl
    · change quatMap (New.evalAt v) q⁻¹.val = _
      rw [hy'_eq, map_add, map_one, map_zsmul, hm_eq, mul_smul]; rfl
  let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have h_cont_right (u : D.QuatAdelic) : Continuous fun x : D.QuatAdelic ↦ x * u⁻¹ :=
    continuous_id.mul continuous_const
  have h_eq : (congrS_subgroup D 𝒪 S : Set D.QuatAdelic) =
      ⋃ u ∈ (congrS_subgroup D 𝒪 S : Set D.QuatAdelic),
        (fun x : D.QuatAdelic ↦ x * u⁻¹) ⁻¹' (U : Set D.QuatAdelic) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨x, hx, by simp [U.one_mem]⟩,
      fun ⟨u, hu, hxu⟩ ↦ by simpa using (congrS_subgroup D 𝒪 S).mul_mem (hU_le hxu) hu⟩
  rw [h_eq]; exact isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hU_open.preimage (h_cont_right u)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma not_isMaximalCompactAt_of_le_congrS {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {S : Finset (New.FinPlace F)} {K : Subgroup D.QuatAdelic}
    (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (hsub : K ≤ congrS_subgroup D 𝒪 S) {v : New.FinPlace F} (hv : v ∈ S)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    ¬ IsMaximalCompactAt D K v φ_v := by
  intro hmax
  let g₀ : GL (Fin 2) (New.LocInt v) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let _ : GL (Fin 2) (New.LocInt v) := g₀
  obtain ⟨y, hy, hy_eq⟩ := (hsub (hmax.1 g₀) v hv).1
  obtain ⟨M_y, hM_y⟩ := (localOrder_eq_mat_of_isMaximalCompactAt hK_le hmax y).mp hy
  have hy_int : φ_v y 0 1 ∈ New.LocInt v := by rw [← hM_y]; exact (M_y 0 1).2
  have hφ_eq := congrArg (fun z ↦ (φ_v z) 0 1) hy_eq
  rw [congrArg Units.val (evalAt_singleQuatUnit_self' D v _)] at hφ_eq
  change φ_v (φ_v.symm _) 0 1 = φ_v (1 + (v.q : ℤ) • y) 0 1 at hφ_eq
  rw [AlgEquiv.apply_symm_apply] at hφ_eq
  rw [show ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g₀).val 0 1 :
      New.LocField v) = 1 from by simp [g₀],
    show (φ_v (1 + (v.q : ℤ) • y)) 0 1 = (v.q : New.LocField v) * (φ_v y 0 1) from by
      rw [map_add, map_one, map_zsmul, Matrix.add_apply, Matrix.one_apply]; simp] at hφ_eq
  have hq_mem : (v.q : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  have hq_lt : Valued.v (v.q : New.LocField v) < 1 := by
    rw [show (v.q : New.LocField v) = algebraMap F (New.LocField v) ((v.q : 𝓞 F) : F) by simp,
      New.v_algebraMap_eq_intValuation]
    exact (v.intValuation_lt_one_iff_mem _).mpr hq_mem
  have hval := congrArg Valued.v hφ_eq
  rw [map_one, map_mul] at hval
  have hm_lt : Valued.v (v.q : New.LocField v) * Valued.v (φ_v y 0 1) < 1 :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (New.mem_LocInt.mp hy_int)
        (zero_le : 0 ≤ Valued.v (v.q : New.LocField v)))
      (by simpa using hq_lt)
  exact absurd hval.symm hm_lt.ne

omit [Algebra F New.Ω] in
theorem exists_shifted_eigenform_all_phi {D : QuatAlg F} {𝒪 : D.QuatOrder} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (S : Finset (New.FinPlace F))
    (hK_max : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv))
    {f_D : IndefQuatFn D τ₀ w} (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (ha_T : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D)
    (ha_S : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z)
    {ω_D : New.AlgHeckeChar F}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g)
    (T_approx : Finset (New.FinPlace F)) (hT_S : ∀ v ∈ T_approx, v ∉ S)
    (hT_split : ∀ v ∈ T_approx, D.IsSplitAtFinPlace v) :
    ∃ (z₀ : UpperHalfPlane) (𝒪' : D.QuatOrder) (K'' : Subgroup D.QuatAdelic)
      (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
        D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (f_D' : IndefQuatFn D τ₀ w) (S' : Finset (New.FinPlace F)),
      IsOpen (K'' : Set D.QuatAdelic) ∧
      K'' ≤ D.adelicOrderUnits 𝒪' ∧
      (∀ v ∈ T_approx, v ∉ S') ∧
      S ⊆ S' ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
        IsMaximalCompactAt D K'' v (φ' v hv)) ∧
      f_D' ∈ IndefQuatForms D τ₀ hsplit w K'' ∧
      f_D' z₀ 1 ≠ 0 ∧
      (∀ v φ_v, IsMaximalCompactAt D K'' v φ_v →
        indefQuatHeckeT D v φ_v K'' f_D' = a_T v • f_D' ∧
        ∀ z g, f_D' z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) =
          a_S v • f_D' z g) ∧
      (∀ (c : (New.𝔸f F)ˣ) z g,
        f_D' z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D' z g) := by
  obtain ⟨z₀, 𝒪', K', φ', f_D', S', hK'_open, hK'_le, hT_S', hSS', hmax', hf'_mem, hf'_one,
      ha_T', ha_S', hω'⟩ :=
    exists_shifted_eigenform_data φ hK_open hK_le S hK_max hf_D hf_ne a_T a_S ha_T ha_S hω
      T_approx hT_S hT_split
  let K'' : Subgroup D.QuatAdelic := K' ⊓ congrS_subgroup D 𝒪' S'
  have hsingle (v : New.FinPlace F) (hvS' : v ∉ S') (x : (D.atFinPlace v)ˣ) :
      D.singleQuatUnit v x ∈ congrS_subgroup D 𝒪' S' := fun u hu ↦ by
    have huv : u ≠ v := fun h ↦ hvS' (h ▸ hu)
    have h1 : D.evalAt u (D.singleQuatUnit v x) = 1 := Units.ext <| QuaternionAlgebra.ext
      (by change (1 + New.singleAdele v _) u = 1; simp [New.singleAdele_of_ne huv])
      (by change New.singleAdele v _ u = 0; simp [New.singleAdele_of_ne huv])
      (by change New.singleAdele v _ u = 0; simp [New.singleAdele_of_ne huv])
      (by change New.singleAdele v _ u = 0; simp [New.singleAdele_of_ne huv])
    exact ⟨⟨0, (D.localOrder 𝒪' u).zero_mem, by rw [h1]; simp⟩,
      ⟨0, (D.localOrder 𝒪' u).zero_mem, by rw [map_inv, h1, inv_one]; simp⟩⟩
  refine ⟨z₀, 𝒪', K'', φ', f_D', S', hK'_open.inter (isOpen_congrS_subgroup D 𝒪' S'),
    inf_le_left.trans hK'_le, hT_S', hSS',
    fun v hv hvS' ↦ ⟨fun g ↦ ⟨(hmax' v hv hvS').1 g, hsingle v hvS' _⟩,
      fun q hq ↦ (hmax' v hv hvS').2 q hq.1⟩,
    ⟨hf'_mem.1, fun u hu z g ↦ hf'_mem.2.1 u hu.1 z g, hf'_mem.2.2⟩, hf'_one,
    fun v φ_v hmax_v ↦ ?_, hω'⟩
  by_cases hvS' : v ∈ S'
  · exact absurd hmax_v (not_isMaximalCompactAt_of_le_congrS (inf_le_left.trans hK'_le) inf_le_right hvS' φ_v)
  · have hv_split : D.IsSplitAtFinPlace v := ⟨φ_v⟩
    obtain ⟨hT_eq, hdiag_eq⟩ := indefQuatHeckeT_eq_of_isMaximalCompactAt D v φ_v (φ' v hv_split)
      inf_le_left hmax_v (hmax' v hv_split hvS') hf'_mem.2.1
    exact ⟨hT_eq.trans (ha_T' v hv_split hvS'), fun z g ↦ by rw [hdiag_eq]; exact ha_S' v hv_split hvS' z g⟩

end UniversalPhiShift

end Lib.HilbertGalois.Carayol
