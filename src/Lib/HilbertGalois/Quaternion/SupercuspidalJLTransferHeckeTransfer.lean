module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeKill
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeTransferAux
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.HilbertGalois.Quaternion.IndefCompactQuot
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAwayOp
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeConv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeIdemp
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeTransferBase
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatch
import Lib.HilbertGalois.Quaternion.TraceEigensystemTransfer

/-!
# Main Hecke transfer proof (`exists_indef_transfer_of_definite_cuspidalType_impl`)

Combines `SupercuspidalJLTransferOrbitMatch` (exact trace matching for center-vanishing away
test functions), `centerKillAway` (vanishing on central units away from `q*`),
`trace_proj_centerKill_ne_zero` (non-vanishing of the `P_GL2`-projected trace on `W`),
`trace_jointGenEigenspace_eq_of_trace_word_eq` (transfer to `W' ≠ ⊥`), and
`New.exists_eigenvector_of_commute` (nonzero joint eigenform `f_indef` on `D_{v₀}`).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
  Module Submodule LinearMap
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Implementation of `exists_indef_transfer_of_definite_cuspidalType`. -/
theorem exists_indef_transfer_of_definite_cuspidalType_impl
    [NumberField.IsTotallyReal F]
    (hF : 2 ≤ Module.finrank ℚ F) (k : ℕ) (_hk_odd : Odd k) (_hk : 3 ≤ k)
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : D_v₀.ramFinPlaces = {v₀})
    (𝒪₀ : D_v₀.QuatOrder) (_h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (S : Finset (New.FinPlace F))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (hpair : IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div)
    (hm : quatNeatDepth v₀ ≤ m)
    (hω_triv : ∀ u_v : (New.LocInt v₀)ˣ,
      Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1)
    (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D_inf.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D_inf.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (hcent : ∀ a : Fˣ, D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K' →
      ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (_hproj : IsQuatTestFn D_inf K₀ (localProjTestFn D_inf v₀ (φ_inf v₀) K' c_idemp f_GL2))
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (g : DefiniteQuatFn D_inf w) (hg : IsSupercuspidalForm D_inf w K' K₀ v₀ (φ_inf v₀) c_idemp f_GL2 g)
    (hg0 : g ≠ 0) (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w_p : New.FinPlace F, w_p ≠ v₀ → w_p ∉ S →
      quatHeckeT D_inf w_p (φ_inf w_p) K₀ g = a_T w_p • g)
    (hS : ∀ w_p : New.FinPlace F, w_p ≠ v₀ → w_p ∉ S →
      quatRightTranslate (D_inf.diagAtPlace w_p (φ_inf w_p) (New.uniformizer w_p) (New.uniformizer w_p)) g =
        a_S w_p • g) :
    ∃ (K_indef : Subgroup D_v₀.QuatAdelic) (f_indef : IndefQuatFn D_v₀ τ₀ w),
      IsOpen (K_indef : Set D_v₀.QuatAdelic) ∧
      K_indef ≤ D_v₀.adelicOrderUnits 𝒪₀ ∧
      (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S →
        IsMaximalCompactAt D_v₀ K_indef w_p (φ_indef w_p hw_p)) ∧
      f_indef ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ w K_indef ∧
      f_indef ≠ 0 ∧
      (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S →
        indefQuatHeckeT D_v₀ w_p (φ_indef w_p hw_p) K_indef f_indef = a_T w_p • f_indef) ∧
      (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S → ∀ z : UpperHalfPlane,
        quatRightTranslate
          (D_v₀.diagAtPlace w_p (φ_indef w_p hw_p) (New.uniformizer w_p) (New.uniformizer w_p))
          (f_indef z) = a_S w_p • f_indef z) := by
  have hsplit_v₀ : ∀ w_p : New.FinPlace F, w_p ≠ v₀ → D_v₀.IsSplitAtFinPlace w_p := by
    intro w_p hw_p; by_contra hnot
    have hmem : w_p ∈ D_v₀.ramFinPlaces := hnot
    rw [hram, Set.mem_singleton_iff] at hmem; exact hw_p hmem
  obtain ⟨iso⟩ := exists_awayConjIso D_inf D_v₀ v₀ φ_inf hsplit_v₀ 𝒪₀ φ_indef halign S K₀
    hK₀_open hK₀_cpt hmax
  let K_indef := indefLevelSubgroup iso 𝒪₀ m
  obtain ⟨hK_indef_open, hK_indef_cpt⟩ := isOpen_and_isCompact_indefLevel hK₀_open hK₀_cpt iso 𝒪₀ m
  have hK_indef_le := indefLevel_le_adelicOrderUnits iso 𝒪₀ m halign hmax
  have hK_indef_max := fun w_p hw_p hwS ↦ isMaximalCompactAt_indefLevel iso 𝒪₀ m hmax w_p hw_p hwS
  let V := DefiniteQuatForms D_inf w K₀; let V' := IndefQuatForms D_v₀ τ₀ hsplit₀ w K_indef
  let _ : FiniteDimensional ℂ V := finiteDimensional_definiteQuatForms D_inf hdef w K₀ hK₀_open
  let _ : FiniteDimensional ℂ V' :=
    finiteDimensional_indefQuatForms D_v₀ τ₀ hsplit₀ hcurve hF w K_indef hK_indef_open hK_indef_cpt
  let K_away := K_away_inf D_inf v₀ K₀; let J₂ := New.localCongruence (Fin 2) v₀ m
  let J_div := divCongruence D_v₀ 𝒪₀ v₀ m; let c_div := sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp
  have hKaway_ind := isGrpTestFn_grpInd K_away; have hJ₂_ind := isGrpTestFn_grpInd J₂
  have hJdiv_ind := isGrpTestFn_grpInd J_div
  have hf_GL2_grp : IsGrpTestFn J₂ (c_idemp • f_GL2) :=
    isGrpTestFn_of_localIntGL v₀ m (fun g_v hg_v ↦ hpair.supp_gl2 g_v fun h0 ↦ hg_v (by simp [h0]))
      fun u hu x ↦ ⟨by simp [(hpair.biinv_gl2 u hu x).1], by simp [(hpair.biinv_gl2 u hu x).2]⟩
  have hf_Div_grp : IsGrpTestFn J_div (c_div • f_Div) :=
    isGrpTestFn_of_divOrderUnits D_v₀ 𝒪₀ v₀ m
      (fun x hx ↦ hpair.supp_div x fun h0 ↦ hx (by simp [h0]))
      fun u hu x ↦ ⟨by simp [(hpair.biinv_div u hu x).1], by simp [(hpair.biinv_div u hu x).2]⟩
  let toDef {φ} (hφ : IsGrpTestFn K_away φ) {f} (hf : IsGrpTestFn J₂ f) :=
    isQuatTestFn_defTestFn' D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ hφ hf
  let toIndef {φ} (hφ : IsGrpTestFn K_away φ) {f} (hf : IsGrpTestFn J_div f) :=
    isQuatTestFn_indefTestFn' iso 𝒪₀ m hφ hf
  let defLin {f} (hf : IsGrpTestFn J₂ f) (φ : quatAwaySubgroup D_inf v₀ → ℂ)
      (hφ : IsGrpTestFn K_away φ) : End ℂ V :=
    (quatConvLin D_inf w K₀ (toDef hφ hf)).restrict fun _ h ↦
      quatConvOp_mem_definiteQuatForms D_inf w K₀ (toDef hφ hf) h
  let indefLin {f} (hf : IsGrpTestFn J_div f) (φ : quatAwaySubgroup D_inf v₀ → ℂ)
      (hφ : IsGrpTestFn K_away φ) : End ℂ V' :=
    (indefConvLin D_v₀ τ₀ w K_indef (toIndef hφ hf)).restrict fun _ h ↦
      indefConvOp_mem_indefQuatForms D_v₀ τ₀ hsplit₀ w K_indef (toIndef hφ hf) h
  let defOp := defLin hJ₂_ind; let defB := defLin hf_GL2_grp
  let indefOp := indefLin hJdiv_ind; let indefB := indefLin hf_Div_grp
  let P_GL2 := defB (grpInd K_away) hKaway_ind; let P_Div := indefB (grpInd K_away) hKaway_ind
  have defOp_congr {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂)
      (hφ : φ₁ = φ₂) : defOp φ₁ h₁ = defOp φ₂ h₂ := by subst hφ; rfl
  have indefOp_congr {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂)
      (hφ : φ₁ = φ₂) : indefOp φ₁ h₁ = indefOp φ₂ h₂ := by subst hφ; rfl
  have defLin_mul {f₁ f₂ φ₁ φ₂} (hf₁ : IsGrpTestFn J₂ f₁) (hf₂ : IsGrpTestFn J₂ f₂)
      (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      defLin hf₁ φ₁ h₁ * defLin hf₂ φ₂ h₂ =
        defLin (isGrpTestFn_grpConv J₂ hf₁ hf₂) (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀) φ₁ f₁)
          (quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀) φ₂ f₂) x.1) = _
      exact quatConvOp_defTestFn_grpConv D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char
        hmax_v₀ w h₁ h₂ hf₁ hf₂ x.2.2.2
  have indefLin_mul {f₁ f₂ φ₁ φ₂} (hf₁ : IsGrpTestFn J_div f₁) (hf₂ : IsGrpTestFn J_div f₂)
      (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      indefLin hf₁ φ₁ h₁ * indefLin hf₂ φ₂ h₂ =
        indefLin (isGrpTestFn_grpConv J_div hf₁ hf₂) (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso φ₁ f₁)
          (indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso φ₂ f₂) x.1) = _
      exact indefConvOp_indefTestFn_grpConv iso 𝒪₀ m τ₀ w h₁ h₂ hf₁ hf₂ (fun u hu z g ↦ x.2.2.1 u hu z g)
  have defOp_mul_gen {f₁ f₂ f φ₁ φ₂ φ} (hf₁ : IsGrpTestFn J₂ f₁) (hf₂ : IsGrpTestFn J₂ f₂)
      (hf : IsGrpTestFn J₂ f) (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂)
      (h : IsGrpTestFn K_away φ) (hφ : grpConv K_away φ₁ φ₂ = φ) (hf_eq : grpConv J₂ f₁ f₂ = f) :
      defLin hf₁ φ₁ h₁ * defLin hf₂ φ₂ h₂ = defLin hf φ h := by
    subst hφ hf_eq; exact defLin_mul hf₁ hf₂ h₁ h₂
  have indefOp_mul_gen {f₁ f₂ f φ₁ φ₂ φ} (hf₁ : IsGrpTestFn J_div f₁) (hf₂ : IsGrpTestFn J_div f₂)
      (hf : IsGrpTestFn J_div f) (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂)
      (h : IsGrpTestFn K_away φ) (hφ : grpConv K_away φ₁ φ₂ = φ) (hf_eq : grpConv J_div f₁ f₂ = f) :
      indefLin hf₁ φ₁ h₁ * indefLin hf₂ φ₂ h₂ = indefLin hf φ h := by
    subst hφ hf_eq; exact indefLin_mul hf₁ hf₂ h₁ h₂
  have h_defOp_mul {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      defOp φ₁ h₁ * defOp φ₂ h₂ = defOp (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    defOp_mul_gen hJ₂_ind hJ₂_ind hJ₂_ind h₁ h₂ (isGrpTestFn_grpConv K_away h₁ h₂) rfl (grpConv_grpInd_left J₂ hJ₂_ind)
  have h_defB_mul_op {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      defB φ₁ h₁ * defOp φ₂ h₂ = defB (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    defOp_mul_gen hf_GL2_grp hJ₂_ind hf_GL2_grp h₁ h₂ (isGrpTestFn_grpConv K_away h₁ h₂) rfl (grpConv_grpInd_right J₂ hf_GL2_grp)
  have h_defOp_P {φ} (hφ : IsGrpTestFn K_away φ) : defOp φ hφ * P_GL2 = defB φ hφ ∧ P_GL2 * defOp φ hφ = defB φ hφ :=
    ⟨defOp_mul_gen hJ₂_ind hf_GL2_grp hf_GL2_grp hφ hKaway_ind hφ (grpConv_grpInd_right K_away hφ) (grpConv_grpInd_left J₂ hf_GL2_grp),
     defOp_mul_gen hf_GL2_grp hJ₂_ind hf_GL2_grp hKaway_ind hφ hφ (grpConv_grpInd_left K_away hφ) (grpConv_grpInd_right J₂ hf_GL2_grp)⟩
  have h_indefOp_mul {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      indefOp φ₁ h₁ * indefOp φ₂ h₂ = indefOp (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    indefOp_mul_gen hJdiv_ind hJdiv_ind hJdiv_ind h₁ h₂ (isGrpTestFn_grpConv K_away h₁ h₂) rfl (grpConv_grpInd_left J_div hJdiv_ind)
  have h_indefB_mul_op {φ₁ φ₂} (h₁ : IsGrpTestFn K_away φ₁) (h₂ : IsGrpTestFn K_away φ₂) :
      indefB φ₁ h₁ * indefOp φ₂ h₂ = indefB (grpConv K_away φ₁ φ₂) (isGrpTestFn_grpConv K_away h₁ h₂) :=
    indefOp_mul_gen hf_Div_grp hJdiv_ind hf_Div_grp h₁ h₂ (isGrpTestFn_grpConv K_away h₁ h₂) rfl (grpConv_grpInd_right J_div hf_Div_grp)
  have h_indefOp_P {φ} (hφ : IsGrpTestFn K_away φ) : indefOp φ hφ * P_Div = indefB φ hφ ∧ P_Div * indefOp φ hφ = indefB φ hφ :=
    ⟨indefOp_mul_gen hJdiv_ind hf_Div_grp hf_Div_grp hφ hKaway_ind hφ (grpConv_grpInd_right K_away hφ) (grpConv_grpInd_left J_div hf_Div_grp),
     indefOp_mul_gen hf_Div_grp hJdiv_ind hf_Div_grp hKaway_ind hφ hφ (grpConv_grpInd_left K_away hφ) (grpConv_grpInd_right J_div hf_Div_grp)⟩
  let PlaceAway := {p : New.FinPlace F // p ≠ v₀ ∧ p ∉ S}; let I := PlaceAway ⊕ PlaceAway
  let placeOf : I → New.FinPlace F := Sum.elim Subtype.val Subtype.val
  let ψ : I → quatAwaySubgroup D_inf v₀ → ℂ :=
    Sum.elim (fun p ↦ awayHeckeT D_inf v₀ φ_inf K₀ p.1 p.2.1) (fun p ↦ awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1)
  have hψ : ∀ i : I, IsGrpTestFn K_away (ψ i)
    | .inl p => isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away hK₀_char hmax_v₀ p.1 p.2.1
    | .inr p => isGrpTestFn_awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1
  let θ : I → ℂ := Sum.elim (fun p ↦ a_T p.1) (fun p ↦ a_S p.1)
  let A_def : I → End ℂ V := fun i ↦ defOp (ψ i) (hψ i); let A_indef : I → End ℂ V' := fun i ↦ indefOp (ψ i) (hψ i)
  have hc {i j : I} := isGrpTestFn_grpConv K_away (hψ i) (hψ j)
  have hA_def_comm : ∀ i j : I, Commute (A_def i) (A_def j) := fun i j ↦ by
    rcases i with p | p <;> rcases j with q | q
    · by_cases hpq : p.1 = q.1
      · cases Subtype.ext hpq; exact Commute.refl _
      · exact LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext <| quatConvOp_awayHeckeT_comm hK₀_open hK₀_cpt
          hK₀_le hK'_away hK₀_char hmax_v₀ hmax hpq p.2.1 p.2.2 q.2.1 q.2.2 hf
    · rw [Commute, SemiconjBy, h_defOp_mul (hψ (.inl p)) (hψ (.inr q)), h_defOp_mul (hψ (.inr q)) (hψ (.inl p))]
      exact defOp_congr hc hc (by
        change grpConv K_away (ψ (.inl p)) (awayHeckeS D_inf v₀ φ_inf K₀ q.1 q.2.1) = _
        rw [← grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ q.1 q.2.1 (hψ (.inl p))]; rfl)
    · rw [Commute, SemiconjBy, h_defOp_mul (hψ (.inr p)) (hψ (.inl q)), h_defOp_mul (hψ (.inl q)) (hψ (.inr p))]
      exact defOp_congr hc hc (by
        change grpConv K_away (awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1) (ψ (.inl q)) = _
        rw [grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ p.1 p.2.1 (hψ (.inl q))]; rfl)
    · rw [Commute, SemiconjBy, h_defOp_mul (hψ (.inr p)) (hψ (.inr q)), h_defOp_mul (hψ (.inr q)) (hψ (.inr p))]
      exact defOp_congr hc hc (by
        change grpConv K_away (awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1) (ψ (.inr q)) = _
        rw [grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ p.1 p.2.1 (hψ (.inr q))]; rfl)
  have hA_indef_comm : ∀ i j : I, Commute (A_indef i) (A_indef j) := fun i j ↦ by
    rcases i with p | p <;> rcases j with q | q
    · by_cases hpq : p.1 = q.1
      · cases Subtype.ext hpq; exact Commute.refl _
      · exact LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext <| indefConvOp_awayHeckeT_comm iso 𝒪₀ m
          hK_indef_open hK_indef_cpt hK_indef_max hpq p.2.1 p.2.2 q.2.1 q.2.2 hf
    · rw [Commute, SemiconjBy, h_indefOp_mul (hψ (.inl p)) (hψ (.inr q)), h_indefOp_mul (hψ (.inr q)) (hψ (.inl p))]
      exact indefOp_congr hc hc (by
        change grpConv K_away (ψ (.inl p)) (awayHeckeS D_inf v₀ φ_inf K₀ q.1 q.2.1) = _
        rw [← grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ q.1 q.2.1 (hψ (.inl p))]; rfl)
    · rw [Commute, SemiconjBy, h_indefOp_mul (hψ (.inr p)) (hψ (.inl q)), h_indefOp_mul (hψ (.inl q)) (hψ (.inr p))]
      exact indefOp_congr hc hc (by
        change grpConv K_away (awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1) (ψ (.inl q)) = _
        rw [grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ p.1 p.2.1 (hψ (.inl q))]; rfl)
    · rw [Commute, SemiconjBy, h_indefOp_mul (hψ (.inr p)) (hψ (.inr q)), h_indefOp_mul (hψ (.inr q)) (hψ (.inr p))]
      exact indefOp_congr hc hc (by
        change grpConv K_away (awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1) (ψ (.inr q)) = _
        rw [grpConv_awayHeckeS_comm D_inf v₀ φ_inf K₀ p.1 p.2.1 (hψ (.inr q))]; rfl)
  obtain ⟨S_sep, hS_def, hS_indef⟩ := exists_finite_sep_commuting A_def A_indef θ
  let S_bad : Finset (New.FinPlace F) := insert v₀ (S ∪ S_sep.image placeOf)
  obtain ⟨q_star, hq_star⟩ := exists_finPlace_notMem S_bad
  have hq_v₀ : q_star ≠ v₀ := fun h ↦ hq_star (by simp [S_bad, h]); have hq_S : q_star ∉ S := fun h ↦ hq_star (by simp [S_bad, h])
  have hq_sep : ∀ i ∈ S_sep, placeOf i ≠ q_star := fun i hi heq ↦
    hq_star (Finset.mem_insert_of_mem (Finset.mem_union_right S (Finset.mem_image.mpr ⟨i, hi, heq⟩)))
  let q_pl : PlaceAway := ⟨q_star, hq_v₀, hq_S⟩; let I' := {i : I // placeOf i ≠ q_star}
  let W : Submodule ℂ V := ⨅ i : I, End.maxGenEigenspace (A_def i) (θ i); let W' : Submodule ℂ V' := ⨅ i : I, End.maxGenEigenspace (A_indef i) (θ i)
  have hW_eq : (⨅ i : I', End.maxGenEigenspace (A_def i.1) (θ i.1)) = W :=
    le_antisymm (by dsimp only [W]; rw [hS_def]; exact le_iInf fun i ↦ le_iInf fun hi ↦ iInf_le_of_le ⟨i, hq_sep i hi⟩ le_rfl)
      (le_iInf fun i ↦ iInf_le _ i.1)
  have hW'_eq : (⨅ i : I', End.maxGenEigenspace (A_indef i.1) (θ i.1)) = W' :=
    le_antisymm (by dsimp only [W']; rw [hS_indef]; exact le_iInf fun i ↦ le_iInf fun hi ↦ iInf_le_of_le ⟨i, hq_sep i hi⟩ le_rfl)
      (le_iInf fun i ↦ iInf_le _ i.1)
  let φ_B := centerKillAway D_inf v₀ φ_inf K₀ q_star hq_v₀ (a_T q_star)
  have hφ_B := isGrpTestFn_centerKillAway D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le
    hK'_away hK₀_char hmax_v₀ q_star hq_v₀ (a_T q_star)
  let B_away_def := defOp φ_B hφ_B; let B_def := defB φ_B hφ_B
  let B_away_indef := indefOp φ_B hφ_B; let B_indef := indefB φ_B hφ_B
  let d_q : ℂ := awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q_star hq_v₀
  have hB_away_def_eq :
      (a_T q_star ≠ 0 → B_away_def = A_def (.inl q_pl)) ∧
      (a_T q_star = 0 → B_away_def = (A_def (.inl q_pl)) ^ 2 - d_q • A_def (.inr q_pl)) := by
    refine ⟨fun ha ↦ defOp_congr hφ_B (hψ (.inl q_pl)) (by simp [centerKillAway, ha, ψ, q_pl]), fun ha ↦ ?_⟩
    have h_sq := h_defOp_mul (hψ (.inl q_pl)) (hψ (.inl q_pl))
    refine (defOp_congr hφ_B (isGrpTestFn_centerKillAway D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
      hK₀_le hK'_away hK₀_char hmax_v₀ q_star hq_v₀ 0) (by simp [ha])).trans <|
      LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [sq, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower]
    rw [show ((A_def (.inl q_pl) * A_def (.inl q_pl)) x).1 = _ from
      congrArg (fun E : End ℂ V ↦ (E x).1) h_sq]
    change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
        (centerKillAway D_inf v₀ φ_inf K₀ q_star hq_v₀ 0) (grpInd J₂)) x.1 = _
    exact defTestFn_centerKill_zero_sub hK₀_le hK'_away hK₀_char hmax_v₀ hq_v₀
      (isGrpTestFn_grpConv K_away (hψ (.inl q_pl)) (hψ (.inl q_pl))) (hψ (.inr q_pl)) x.1
  have hB_away_indef_eq :
      (a_T q_star ≠ 0 → B_away_indef = A_indef (.inl q_pl)) ∧
      (a_T q_star = 0 → B_away_indef = (A_indef (.inl q_pl)) ^ 2 - d_q • A_indef (.inr q_pl)) := by
    refine ⟨fun ha ↦ indefOp_congr hφ_B (hψ (.inl q_pl)) (by simp [centerKillAway, ha, ψ, q_pl]), fun ha ↦ ?_⟩
    have h_sq := h_indefOp_mul (hψ (.inl q_pl)) (hψ (.inl q_pl))
    refine (indefOp_congr hφ_B (isGrpTestFn_centerKillAway D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
      hK₀_le hK'_away hK₀_char hmax_v₀ q_star hq_v₀ 0) (by simp [ha])).trans <|
      LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [sq, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower]
    rw [show ((A_indef (.inl q_pl) * A_indef (.inl q_pl)) x).1 = _ from
      congrArg (fun E : End ℂ V' ↦ (E x).1) h_sq]
    change indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso
        (centerKillAway D_inf v₀ φ_inf K₀ q_star hq_v₀ 0) (grpInd J_div)) x.1 = _
    exact indefTestFn_centerKill_zero_sub iso 𝒪₀ m hq_v₀
      (isGrpTestFn_grpConv K_away (hψ (.inl q_pl)) (hψ (.inl q_pl))) (hψ (.inr q_pl)) x.1
  have hPA_def (i : I) : Commute P_GL2 (A_def i) := (h_defOp_P (hψ i)).2.trans (h_defOp_P (hψ i)).1.symm
  have hPA_indef (i : I) : Commute P_Div (A_indef i) := (h_indefOp_P (hψ i)).2.trans (h_indefOp_P (hψ i)).1.symm
  have hPB_def : Commute P_GL2 B_away_def := (h_defOp_P hφ_B).2.trans (h_defOp_P hφ_B).1.symm
  have hB_away_def_comm (i : I) : Commute B_away_def (A_def i) := by
    by_cases ha : a_T q_star ≠ 0
    · rw [hB_away_def_eq.1 ha]; exact hA_def_comm _ i
    · rw [hB_away_def_eq.2 (not_not.mp ha)]
      exact ((hA_def_comm _ i).pow_left 2).sub_left ((hA_def_comm _ i).smul_left d_q)
  have hB_away_indef_comm (i : I) : Commute B_away_indef (A_indef i) := by
    by_cases ha : a_T q_star ≠ 0
    · rw [hB_away_indef_eq.1 ha]; exact hA_indef_comm _ i
    · rw [hB_away_indef_eq.2 (not_not.mp ha)]
      exact ((hA_indef_comm _ i).pow_left 2).sub_left ((hA_indef_comm _ i).smul_left d_q)
  have hB_def_comm (i : I) : Commute B_def (A_def i) := by
    dsimp only [B_def]; rw [← (h_defOp_P hφ_B).1]; exact (hB_away_def_comm i).mul_left (hPA_def i)
  have hB_indef_comm (i : I) : Commute B_indef (A_indef i) := by
    dsimp only [B_indef]; rw [← (h_indefOp_P hφ_B).1]; exact (hB_away_indef_comm i).mul_left (hPA_indef i)
  have h_defOp_id : defOp (grpInd K_away) hKaway_ind = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by
    change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀) (grpInd K_away) (grpInd J₂)) x.1 = x.1
    rw [defTestFn_grpInd_away D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀]
    exact quatConvOp_grpInd D_inf w K₀ (fun u hu y ↦ x.2.2.2 u hu y)
  have h_indefOp_id : indefOp (grpInd K_away) hKaway_ind = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by
    change indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso (grpInd K_away) (grpInd J_div)) x.1 = x.1
    rw [indefTestFn_grpInd_away iso 𝒪₀ m]
    exact indefConvOp_grpInd D_v₀ τ₀ w K_indef (fun u hu z y ↦ x.2.2.1 u hu z y)
  let wordTail (L : List I') : quatAwaySubgroup D_inf v₀ → ℂ :=
    L.foldr (fun i acc ↦ grpConv K_away (ψ i.1) acc) (grpInd K_away)
  have hword_grp (L : List I') : IsGrpTestFn K_away (wordTail L) := by
    induction L with | nil => exact hKaway_ind | cons i L ih => exact isGrpTestFn_grpConv K_away (hψ i.1) ih
  have hword_int (L : List I') : ∀ x, wordTail L x ≠ 0 → AwayIntAt D_inf v₀ φ_inf q_star x := by
    have hq_max := hmax q_star hq_v₀ hq_S
    induction L with
    | nil => exact fun x hx ↦ awayIntAt_grpInd hq_max x hx
    | cons i L ih =>
      refine awayIntAt_grpConv (fun x hx ↦ ?_) ih
      rcases hi : i.1 with p | p
      · exact awayIntAt_awayHeckeT hq_max (by simpa [placeOf, hi] using i.2) p.2.1 x (by simpa [ψ, hi] using hx)
      · exact awayIntAt_awayHeckeS hq_max (by simpa [placeOf, hi] using i.2) p.2.1 x (by simpa [ψ, hi] using hx)
  have h_def_prod (L : List I') : (L.map fun i : I' ↦ A_def i.1).prod = defOp (wordTail L) (hword_grp L) := by
    induction L with
    | nil => exact h_defOp_id.symm
    | cons i L ih => rw [List.map_cons, List.prod_cons, ih]; exact defOp_mul_gen hJ₂_ind hJ₂_ind hJ₂_ind (hψ i.1) (hword_grp L) (hword_grp (i :: L)) rfl (grpConv_grpInd_left J₂ hJ₂_ind)
  have h_indef_prod (L : List I') : (L.map fun i : I' ↦ A_indef i.1).prod = indefOp (wordTail L) (hword_grp L) := by
    induction L with
    | nil => exact h_indefOp_id.symm
    | cons i L ih => rw [List.map_cons, List.prod_cons, ih]; exact indefOp_mul_gen hJdiv_ind hJdiv_ind hJdiv_ind (hψ i.1) (hword_grp L) (hword_grp (i :: L)) rfl (grpConv_grpInd_left J_div hJdiv_ind)
  have h_word_tr (L : List I') :
      LinearMap.trace ℂ V (B_def * (L.map fun i : I' ↦ A_def i.1).prod) =
        LinearMap.trace ℂ V' (B_indef * (L.map fun i : I' ↦ A_indef i.1).prod) := by
    rw [h_def_prod L, h_indef_prod L, h_defB_mul_op hφ_B (hword_grp L), h_indefB_mul_op hφ_B (hword_grp L)]
    have hcent_w := centerKillAway_grpConv_vanishes_center D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
      hK₀_le hK'_away hK₀_char hmax_v₀ q_star hq_v₀ (hmax q_star hq_v₀ hq_S) (a_T q_star) (hword_int L)
    have hgw := isGrpTestFn_grpConv K_away hφ_B (hword_grp L)
    exact trace_defTestFn_eq_trace_indefTestFn hF k D_inf hdef φ_inf τ₀ v₀ D_v₀ hsplit₀ hcurve hram 𝒪₀
      φ_indef halign S ω m c_idemp f_GL2 f_Div hpair hm hω_triv K' K₀ hK'_open hK'_cpt hK₀_open
      hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ hmax hcent w hw hw₀ hconst iso
      _ hgw.1 hgw.2.1 hgw.2.2 hcent_w (toDef hgw hf_GL2_grp) (toIndef hgw hf_Div_grp)
      hK_indef_open hK_indef_cpt
  let W_res := ⨅ i : I', End.maxGenEigenspace (A_def i.1) (θ i.1); let W'_res := ⨅ i : I', End.maxGenEigenspace (A_indef i.1) (θ i.1)
  have hB_W_mem : ∀ v ∈ W_res, B_def v ∈ W_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hB_def_comm i.1) (fun i ↦ θ i.1)
  have hB_W'_mem : ∀ v' ∈ W'_res, B_indef v' ∈ W'_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hB_indef_comm i.1) (fun i ↦ θ i.1)
  have h_tr_W := trace_jointGenEigenspace_eq_of_trace_word_eq
    (fun i j : I' ↦ hA_def_comm i.1 j.1) (fun i j : I' ↦ hA_indef_comm i.1 j.1)
    (fun i : I' ↦ hB_def_comm i.1) (fun i : I' ↦ hB_indef_comm i.1)
    (fun i : I' ↦ θ i.1) h_word_tr hB_W_mem hB_W'_mem
  have hg_mem : g ∈ V := hg.1
  have hg_eig (i : I) : A_def i ⟨g, hg_mem⟩ = θ i • ⟨g, hg_mem⟩ := Subtype.ext <| by
    rcases i with p | p
    · change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
          (awayHeckeT D_inf v₀ φ_inf K₀ p.1 p.2.1) (grpInd J₂)) g = a_T p.1 • g
      rw [quatConvOp_awayHeckeT_eq_quatHeckeT D_inf w v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
        hK₀_le hK'_away hK₀_char hmax_v₀ p.1 p.2.1 hg_mem]
      exact hT p.1 p.2.1 p.2.2
    · change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
          (awayHeckeS D_inf v₀ φ_inf K₀ p.1 p.2.1) (grpInd J₂)) g = a_S p.1 • g
      rw [quatConvOp_awayHeckeS_eq_rightTranslate D_inf w v₀ φ_inf m K' K₀
        hK₀_le hK'_away hK₀_char hmax_v₀ p.1 p.2.1 hg_mem]
      exact hS p.1 p.2.1 p.2.2
  have hg_W : (⟨g, hg_mem⟩ : V) ∈ W_res :=
    (Submodule.mem_iInf _).2 fun i ↦ End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hg_eig i.1))
  have hP_W_mem : ∀ v ∈ W_res, P_GL2 v ∈ W_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hPA_def i.1) _
  have hT_W_mem : ∀ v ∈ W_res, A_def (.inl q_pl) v ∈ W_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hA_def_comm (.inl q_pl) i.1) _
  have hS_W_mem : ∀ v ∈ W_res, A_def (.inr q_pl) v ∈ W_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hA_def_comm (.inr q_pl) i.1) _
  have hBa_W_mem : ∀ v ∈ W_res, B_away_def v ∈ W_res :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute (fun i : I' ↦ hB_away_def_comm i.1) _
  have hP_idemp : P_GL2 * P_GL2 = P_GL2 :=
    defOp_mul_gen hf_GL2_grp hf_GL2_grp hf_GL2_grp hKaway_ind hKaway_ind hKaway_ind
      (grpConv_grpInd_left K_away hKaway_ind) (grpConv_supercuspidal_idemp hpair)
  have hgP : P_GL2 ⟨g, hg_mem⟩ = ⟨g, hg_mem⟩ := Subtype.ext <| by
    change quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀) (grpInd K_away) (c_idemp • f_GL2)) g = g
    rw [← localProjTestFn_eq_defTestFn D_inf v₀ (φ_inf v₀) K' K₀ hK₀_le hK'_away hmax_v₀ c_idemp hpair.supp_gl2]
    exact hg.2
  have h_tr_ne0 : LinearMap.trace ℂ ↥W_res (B_def.restrict hB_W_mem) ≠ 0 := by
    let P_W := P_GL2.restrict hP_W_mem; let T_W := (A_def (.inl q_pl)).restrict hT_W_mem; let S_W := (A_def (.inr q_pl)).restrict hS_W_mem; let Ba_W := B_away_def.restrict hBa_W_mem
    have resEq {A B : End ℂ W_res} (h : ∀ v : W_res, (A v).1 = (B v).1) : A = B := LinearMap.ext fun v ↦ Subtype.ext (h v)
    have ev {E₁ E₂ : End ℂ V} (h : E₁ = E₂) (v : W_res) := congrArg (fun E : End ℂ V ↦ E v.1) h
    rw [resEq (A := B_def.restrict hB_W_mem) (B := Ba_W * P_W) fun v ↦ ev (h_defOp_P hφ_B).1.symm v]
    refine trace_proj_centerKill_ne_zero P_W T_W S_W Ba_W (resEq fun v ↦ ev hP_idemp v)
      (resEq fun v ↦ ev (hPA_def (.inl q_pl)).eq v) (resEq fun v ↦ ev (hPA_def (.inr q_pl)).eq v) (resEq fun v ↦ ev hPB_def.eq v) ⟨⟨g, hg_mem⟩, hg_W⟩
      (fun h0 ↦ hg0 (congrArg (fun x : W_res ↦ x.1.1) h0)) (Subtype.ext hgP)
      (a_T q_star) (a_S q_star) d_q
      (Nat.cast_ne_zero.mpr (awayHeckeTCosetCard_pos D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
        hK₀_le hK'_away hK₀_char hmax_v₀ q_star hq_v₀).ne')
      (awayDiagS_eigenvalue_ne_zero D_inf w _ g hg0 (a_S q_star) (hS q_star hq_v₀ hq_S))
      (fun x ↦ mem_maxGenEigenspace_restrict hT_W_mem _ x ((Submodule.mem_iInf fun i : I ↦ End.maxGenEigenspace (A_def i) (θ i)).1 (show x.1 ∈ W from hW_eq ▸ (x.2 : x.1 ∈ ⨅ i : I', End.maxGenEigenspace (A_def i.1) (θ i.1))) (Sum.inl q_pl)))
      (fun x ↦ mem_maxGenEigenspace_restrict hS_W_mem _ x ((Submodule.mem_iInf fun i : I ↦ End.maxGenEigenspace (A_def i) (θ i)).1 (show x.1 ∈ W from hW_eq ▸ (x.2 : x.1 ∈ ⨅ i : I', End.maxGenEigenspace (A_def i.1) (θ i.1))) (Sum.inr q_pl)))
      ⟨fun ha ↦ resEq fun v ↦ ev (hB_away_def_eq.1 ha) v, fun ha ↦ resEq fun v ↦ by simpa [T_W, S_W, Ba_W, sq] using ev (hB_away_def_eq.2 ha) v⟩
  have hW'_ne : W' ≠ ⊥ := fun hbot ↦ h_tr_ne0 <| by
    have : Subsingleton ↥(⨅ i : I', End.maxGenEigenspace (A_indef i.1) (θ i.1)) := Submodule.subsingleton_iff_eq_bot.mpr (hW'_eq.trans hbot)
    rw [h_tr_W, Subsingleton.elim (B_indef.restrict hB_W'_mem) 0, map_zero]
  obtain ⟨x', hx'0, hx'_eig⟩ := exists_joint_eigenvector_of_inf_maxGen_ne_bot hA_indef_comm θ hW'_ne
  refine ⟨K_indef, x'.1, hK_indef_open, hK_indef_le, hK_indef_max, x'.2,
    fun h0 ↦ hx'0 (Subtype.ext h0), fun w_p hw_p hwS ↦ ?_, fun w_p hw_p hwS z ↦ ?_⟩
  · have h := congrArg Subtype.val (hx'_eig (.inl ⟨w_p, hw_p, hwS⟩))
    change indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ w_p hw_p) (grpInd J_div)) x'.1 = a_T w_p • x'.1 at h
    rwa [indefConvOp_awayHeckeT_eq_indefQuatHeckeT w iso 𝒪₀ m hK_indef_open hK_indef_cpt hsplit₀ w_p hw_p hwS x'.2] at h
  · have h := congrFun (congrArg Subtype.val (hx'_eig (.inr ⟨w_p, hw_p, hwS⟩))) z
    change (indefConvOp D_v₀ τ₀ w K_indef (indefTestFn iso (awayHeckeS D_inf v₀ φ_inf K₀ w_p hw_p) (grpInd J_div)) x'.1) z = a_S w_p • x'.1 z at h
    rwa [indefConvOp_awayHeckeS_eq_rightTranslate w iso 𝒪₀ m hsplit₀ w_p hw_p hwS x'.2] at h
end Lib.HilbertGalois.SJL
