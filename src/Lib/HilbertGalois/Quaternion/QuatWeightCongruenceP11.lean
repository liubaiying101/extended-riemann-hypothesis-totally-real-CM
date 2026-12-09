module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP09
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP08
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP10
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EigenformSpan
open DoubleCoset ComplexConjugate Pointwise

/-- Every supercuspidal form of general weight `w` (`2 ≤ w.k`, `2*detPow + k = k`) lies in the
`ℂ`-span of nonzero simultaneous `{T_{w'}, S_{w'}}`-eigenforms (`w' ≠ v₀, w' ∉ S`). -/
lemma exists_supercuspidal_span_eigenforms (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (w_wt : QuatWeight F) (hw2 : ∀ τ, 2 ≤ w_wt.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w_wt.detPow τ + (w_wt.k τ : ℤ) = (k : ℤ))
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (v₀ : New.FinPlace F) (S : Finset (New.FinPlace F))
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀) (m : ℕ)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔
      Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ (φ v₀))
    (hmax_K₀ : ∀ wn : New.FinPlace F, wn ≠ v₀ → wn ∉ S → IsMaximalCompactAt D K₀ wn (φ wn))
    (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    {g₀ : DefiniteQuatFn D w_wt}
    (hg₀ : IsSupercuspidalForm D w_wt K' K₀ v₀ (φ v₀) c_idemp f_GL2 g₀) :
    g₀ ∈ Submodule.span ℂ { g : DefiniteQuatFn D w_wt |
      IsSupercuspidalForm D w_wt K' K₀ v₀ (φ v₀) c_idemp f_GL2 g ∧ g ≠ 0 ∧
      ∃ a_T a_S : New.FinPlace F → ℂ,
        (∀ wn : New.FinPlace F, wn ≠ v₀ → wn ∉ S → quatHeckeT D wn (φ wn) K₀ g = a_T wn • g) ∧
        (∀ wn : New.FinPlace F, wn ≠ v₀ → wn ∉ S →
          quatRightTranslate (D.diagAtPlace wn (φ wn) (New.uniformizer wn) (New.uniformizer wn)) g =
            a_S wn • g) } := by
  classical
  have : FiniteDimensional ℂ (DefiniteQuatForms D w_wt K₀) :=
    finiteDimensional_definiteQuatForms D hdef w_wt K₀ hK₀_open
  let ψ := localProjTestFn D v₀ (φ v₀) K' c_idemp f_GL2
  let V : Submodule ℂ (DefiniteQuatForms D w_wt K₀) :=
    { carrier := { f | quatConvOp D w_wt K₀ ψ f.1 = f.1 }
      zero_mem' := by
        have hψ : IsQuatTestFn D K₀ ψ :=
          isQuatTestFn_localProjTestFn D v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char
            c_idemp f_GL2 hbiinv
        ext x idx; exact congrFun (congrFun (quatConvLin D w_wt K₀ hψ |>.map_zero) x) idx
      add_mem' {a b} ha hb := by
        have hψ : IsQuatTestFn D K₀ ψ :=
          isQuatTestFn_localProjTestFn D v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char
            c_idemp f_GL2 hbiinv
        change quatConvLin D w_wt K₀ hψ (a.1 + b.1) = a.1 + b.1
        rw [map_add]; exact congrArg₂ (· + ·) ha hb
      smul_mem' c {a} ha := by
        have hψ : IsQuatTestFn D K₀ ψ :=
          isQuatTestFn_localProjTestFn D v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char
            c_idemp f_GL2 hbiinv
        change quatConvLin D w_wt K₀ hψ (c • a.1) = c • a.1
        rw [map_smul]; exact congrArg (c • ·) ha }
  let GoodPlace := { wn : New.FinPlace F // wn ≠ v₀ ∧ wn ∉ S }
  let z_of (wn : New.FinPlace F) : D.QuatAdelic :=
    D.diagAtPlace wn (φ wn) (New.uniformizer wn) (New.uniformizer wn)
  have hz_cent (wn : New.FinPlace F) : ∀ a, a * z_of wn = z_of wn * a :=
    diagAtPlace_same_central D wn (φ wn) (New.uniformizer wn)
  have hT_mem (wn : GoodPlace) (x : V) :
      quatHeckeT D wn.1 (φ wn.1) K₀ x.1.1 ∈ DefiniteQuatForms D w_wt K₀ :=
    quatHeckeOp_mem_definiteQuatForms D w_wt K₀ hK₀_open hK₀_cpt _ x.1.2
  have hT_V (wn : GoodPlace) (x : V) :
      quatConvOp D w_wt K₀ ψ (quatHeckeT D wn.1 (φ wn.1) K₀ x.1.1) =
        quatHeckeT D wn.1 (φ wn.1) K₀ x.1.1 := by
    dsimp only [quatHeckeT, QuatAlg.diagAtPlace]
    rw [← quatHeckeOp_comm_localProjConv D w_wt v₀ wn.1 wn.2.1 (φ v₀) (φ wn.1) K' K₀ hK'_cpt hK₀_open
      hK₀_cpt hK₀_le hK'_away m hK₀_char hmax_v₀ (hmax_K₀ wn.1 wn.2.1 wn.2.2) c_idemp f_GL2 hbiinv _ x.1.2]
    exact congrArg (quatHeckeOp _ K₀) x.2
  have hS_mem (wn : GoodPlace) (x : V) :
      quatRightTranslate (z_of wn.1) x.1.1 ∈ DefiniteQuatForms D w_wt K₀ :=
    quatRightTranslate_mem_definiteQuatForms_of_central D w_wt K₀ _ (hz_cent wn.1) x.1.2
  have hS_V (wn : GoodPlace) (x : V) :
      quatConvOp D w_wt K₀ ψ (quatRightTranslate (z_of wn.1) x.1.1) =
        quatRightTranslate (z_of wn.1) x.1.1 := by
    rw [← quatRightTranslate_comm_localProjConv_of_central D w_wt v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open
      hK₀_le m hK₀_char c_idemp f_GL2 hbiinv _ (hz_cent wn.1) x.1.1]
    exact congrArg (quatRightTranslate (z_of wn.1)) x.2
  have hS_inv_mem (wn : GoodPlace) (x : V) :
      quatRightTranslate (z_of wn.1)⁻¹ x.1.1 ∈ DefiniteQuatForms D w_wt K₀ :=
    quatRightTranslate_mem_definiteQuatForms_of_central D w_wt K₀ _
      (fun a ↦ by rw [diagAtPlace_inv_eq]; exact diagAtPlace_same_central D wn.1 (φ wn.1) _ a) x.1.2
  have hS_inv_V (wn : GoodPlace) (x : V) :
      quatConvOp D w_wt K₀ ψ (quatRightTranslate (z_of wn.1)⁻¹ x.1.1) =
        quatRightTranslate (z_of wn.1)⁻¹ x.1.1 := by
    rw [← quatRightTranslate_comm_localProjConv_of_central D w_wt v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open
      hK₀_le m hK₀_char c_idemp f_GL2 hbiinv _
      (fun a ↦ by rw [diagAtPlace_inv_eq]; exact diagAtPlace_same_central D wn.1 (φ wn.1) _ a) x.1.1]
    exact congrArg (quatRightTranslate (z_of wn.1)⁻¹) x.2
  let OpT (wn : GoodPlace) : Module.End ℂ V :=
    { toFun x := ⟨⟨quatHeckeT D wn.1 (φ wn.1) K₀ x.1.1, hT_mem wn x⟩, hT_V wn x⟩
      map_add' x y := Subtype.ext <| Subtype.ext <| map_add _ x.1.1 y.1.1
      map_smul' c x := Subtype.ext <| Subtype.ext <| map_smul _ c x.1.1 }
  let OpS (wn : GoodPlace) : Module.End ℂ V :=
    { toFun x := ⟨⟨quatRightTranslate (z_of wn.1) x.1.1, hS_mem wn x⟩, hS_V wn x⟩
      map_add' x y := Subtype.ext <| Subtype.ext <| map_add _ x.1.1 y.1.1
      map_smul' c x := Subtype.ext <| Subtype.ext <| map_smul _ c x.1.1 }
  let OpS_inv (wn : GoodPlace) : Module.End ℂ V :=
    { toFun x := ⟨⟨quatRightTranslate (z_of wn.1)⁻¹ x.1.1, hS_inv_mem wn x⟩, hS_inv_V wn x⟩
      map_add' x y := Subtype.ext <| Subtype.ext <| map_add _ x.1.1 y.1.1
      map_smul' c x := Subtype.ext <| Subtype.ext <| map_smul _ c x.1.1 }
  have hS_cancel (wn : GoodPlace) (x : V) : OpS_inv wn (OpS wn x) = x := by
    apply Subtype.ext; apply Subtype.ext; ext g idx
    simp [OpS_inv, OpS, quatRightTranslate, mul_assoc]
  let Op : Bool × GoodPlace → Module.End ℂ V := fun m ↦
    if m.1 then OpT m.2 else OpS m.2
  have hOp_comm (m₁ m₂ : Bool × GoodPlace) (x : V) : Op m₁ (Op m₂ x) = Op m₂ (Op m₁ x) := by
    rcases m₁ with ⟨b₁, w₁⟩; rcases m₂ with ⟨b₂, w₂⟩
    cases b₁ <;> cases b₂
    · apply Subtype.ext; apply Subtype.ext; ext g idx
      simp only [Op, Bool.false_eq_true, ↓reduceIte, OpS, quatRightTranslate, LinearMap.coe_mk,
        AddHom.coe_mk, mul_assoc, hz_cent w₁.1 (z_of w₂.1)]
    · apply Subtype.ext; apply Subtype.ext
      exact (quatHeckeOp_rightTranslate_comm_of_central D w_wt K₀ hK₀_open hK₀_cpt
        _ (z_of w₁.1) (hz_cent w₁.1) x.1.1).symm
    · apply Subtype.ext; apply Subtype.ext
      exact quatHeckeOp_rightTranslate_comm_of_central D w_wt K₀ hK₀_open hK₀_cpt
        _ (z_of w₂.1) (hz_cent w₂.1) x.1.1
    · by_cases hw : w₁.1 = w₂.1
      · have hw' : w₁ = w₂ := Subtype.ext hw; subst hw'; rfl
      · apply Subtype.ext; apply Subtype.ext
        exact quatHeckeT_comm D hw (φ w₁.1) (φ w₂.1) K₀ hK₀_open hK₀_cpt
          (fun _ hk ↦ quat_eval_singleQuatUnit_mem D w₁.1 (φ w₁.1) K₀
            (hmax_K₀ w₁.1 w₁.2.1 w₁.2.2) hk)
          (fun _ hk ↦ quat_eval_singleQuatUnit_mem D w₂.1 (φ w₂.1) K₀
            (hmax_K₀ w₂.1 w₂.2.1 w₂.2.2) hk)
          x.1.2.2.2
  let E_eig : Set V := { v : V | v ≠ 0 ∧ ∃ χ : Bool × GoodPlace → ℂ, ∀ m, Op m v = χ m • v }
  let U : Submodule ℂ V := Submodule.span ℂ E_eig
  have hU_top : U = ⊤ := by
    by_contra hU_ne
    let U_perp : Submodule ℂ V :=
      { carrier := { x : V | ∀ u ∈ U, weightPetersson D k w_wt K₀ u.1.1 x.1.1 = 0 }
        zero_mem' u _ := by
          have h := weightPetersson_smul_right D hdef k w_wt K₀ hK₀_open 0 u.1.1 0
          simpa using h
        add_mem' {x y} hx hy u hu := by
          change weightPetersson D k w_wt K₀ u.1.1 (x.1.1 + y.1.1) = 0
          rw [weightPetersson_add_right D hdef k w_wt K₀ hK₀_open, hx u hu, hy u hu, add_zero]
        smul_mem' c {x} hx u hu := by
          change weightPetersson D k w_wt K₀ u.1.1 (c • x.1.1) = 0
          rw [weightPetersson_smul_right D hdef k w_wt K₀ hK₀_open, hx u hu, mul_zero] }
    have hU_perp_ne : U_perp ≠ ⊥ := by
      have hfinV : Module.Finite ℂ V := inferInstance
      have hfinU : Module.Finite ℂ U := inferInstance
      have hlt : Module.finrank ℂ U < Module.finrank ℂ V := Submodule.finrank_lt hU_ne
      let bU := Module.finBasis ℂ U
      let L : V →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
        { toFun x i := weightPetersson D k w_wt K₀ (bU i).1.1.1 x.1.1
          map_add' x y := funext fun i ↦ weightPetersson_add_right D hdef k w_wt K₀ hK₀_open _ _ _
          map_smul' c x := funext fun i ↦ weightPetersson_smul_right D hdef k w_wt K₀ hK₀_open c _ _ }
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hker
        have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
        have hle : Module.finrank ℂ V ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        simp only [Module.finrank_fin_fun] at hle
        omega
      obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hx_perp : x ∈ U_perp := by
        have hker_mem : ∀ y : U, weightPetersson D k w_wt K₀ y.1.1.1 x.1.1 = 0 := fun y ↦ by
          have hy : y ∈ Submodule.span ℂ (Set.range bU) := by rw [bU.span_eq]; trivial
          induction hy using Submodule.span_induction with
          | zero =>
            have h0 := weightPetersson_smul_left D hdef k w_wt K₀ hK₀_open 0 0 x.1.1
            simpa using h0
          | add a₁ b₁ _ _ ih₁ ih₂ =>
            have hadd := congrArg conj (weightPetersson_add_right D hdef k w_wt K₀ hK₀_open x.1.1 a₁.1.1.1 b₁.1.1.1)
            rw [weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open,
              map_add, weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open,
              weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open] at hadd
            change weightPetersson D k w_wt K₀ (a₁.1.1.1 + b₁.1.1.1) x.1.1 = 0
            rw [hadd, ih₁, ih₂, add_zero]
          | smul c a₁ _ ih =>
            change weightPetersson D k w_wt K₀ (c • a₁.1.1.1) x.1.1 = 0
            rw [weightPetersson_smul_left D hdef k w_wt K₀ hK₀_open, ih, mul_zero]
          | mem _ hbi =>
            rcases hbi with ⟨i, rfl⟩
            exact congrFun (LinearMap.mem_ker.mp hx_ker) i
        exact fun u hu ↦ hker_mem ⟨u, hu⟩
      exact fun hbot ↦ hx_ne (by rw [hbot] at hx_perp; exact hx_perp)
    have hU_perp_stab : ∀ m, ∀ x ∈ U_perp, Op m x ∈ U_perp := by
      intro m x hx u hu
      induction hu using Submodule.span_induction with
      | zero =>
        have h0 := weightPetersson_smul_left D hdef k w_wt K₀ hK₀_open 0 0 (Op m x).1.1
        simpa using h0
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        have hadd := congrArg conj (weightPetersson_add_right D hdef k w_wt K₀ hK₀_open (Op m x).1.1 u₁.1.1 u₂.1.1)
        rw [weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open, map_add,
          weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open,
          weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open] at hadd
        change weightPetersson D k w_wt K₀ (u₁.1.1 + u₂.1.1) (Op m x).1.1 = 0
        rw [hadd, ih₁, ih₂, add_zero]
      | smul c u₁ _ ih =>
        change weightPetersson D k w_wt K₀ (c • u₁.1.1) (Op m x).1.1 = 0
        rw [weightPetersson_smul_left D hdef k w_wt K₀ hK₀_open, ih, mul_zero]
      | mem v hv =>
        rcases hv with ⟨hv0, χ, hχ⟩
        have hχS (wn : GoodPlace) : χ (false, wn) ≠ 0 := fun h0 ↦ hv0 <| by
          have hOpS : OpS wn v = χ (false, wn) • v := hχ (false, wn)
          rw [h0, zero_smul] at hOpS
          simpa [hOpS] using (hS_cancel wn v).symm
        have hv_Sinv (wn : GoodPlace) : OpS_inv wn v = (χ (false, wn))⁻¹ • v := by
          have hOpS : OpS wn v = χ (false, wn) • v := hχ (false, wn)
          have h1 : OpS_inv wn (OpS wn v) = χ (false, wn) • OpS_inv wn v := by
            rw [hOpS, map_smul]
          rw [hS_cancel] at h1
          rw [← one_smul ℂ (OpS_inv wn v), ← inv_mul_cancel₀ (hχS wn), ← smul_smul, ← h1]
        rcases m with ⟨b, wn⟩
        cases b
        · have hadj := weightPetersson_quatHeckeOp_adjoint D hdef hk w_wt hw2 hwk K₀ hK₀_open
            hK₀_cpt (z_of wn.1) x.1.2 v.1.2
          rw [quatHeckeOp_central_eq D w_wt K₀ hK₀_open hK₀_cpt _ (hz_cent wn.1) x.1.2,
            quatHeckeOp_central_eq D w_wt K₀ hK₀_open hK₀_cpt _
              (fun a ↦ by rw [diagAtPlace_inv_eq]; exact diagAtPlace_same_central D wn.1 (φ wn.1) _ a) v.1.2] at hadj
          have hconj := congrArg conj hadj
          rw [weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open, map_mul,
            weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open] at hconj
          change weightPetersson D k w_wt K₀ v.1.1 (quatRightTranslate (z_of wn.1) x.1.1) = 0
          rw [hconj]
          have hSinv_mem : (OpS_inv wn v) ∈ U := by
            rw [hv_Sinv]; exact U.smul_mem _ (Submodule.subset_span ⟨hv0, χ, hχ⟩)
          change conj _ * weightPetersson D k w_wt K₀ (OpS_inv wn v).1.1 x.1.1 = 0
          rw [hx _ hSinv_mem, mul_zero]
        · have hadj := weightPetersson_quatHeckeOp_adjoint D hdef hk w_wt hw2 hwk K₀ hK₀_open
            hK₀_cpt (D.diagAtPlace wn.1 (φ wn.1) (New.uniformizer wn.1) 1) x.1.2 v.1.2
          rw [quatHeckeOp_inv_eq_rightTranslate_comp_heckeT D w_wt wn.1 (φ wn.1) K₀ hK₀_open
            hK₀_cpt (hmax_K₀ wn.1 wn.2.1 wn.2.2) v.1.2] at hadj
          have hconj := congrArg conj hadj
          rw [weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open, map_mul,
            weightPetersson_conj_symm D hdef k w_wt K₀ hK₀_open] at hconj
          change weightPetersson D k w_wt K₀ v.1.1 (quatHeckeT D wn.1 (φ wn.1) K₀ x.1.1) = 0
          dsimp only [quatHeckeT]
          rw [hconj]
          have hST_eq : (OpS_inv wn (OpT wn v)).1.1 =
              quatRightTranslate (z_of wn.1)⁻¹ (quatHeckeT D wn.1 (φ wn.1) K₀ v.1.1) := rfl
          have hST_mem : OpS_inv wn (OpT wn v) ∈ U := by
            have hOpT : OpT wn v = χ (true, wn) • v := hχ (true, wn)
            rw [hOpT, map_smul, hv_Sinv]
            exact U.smul_mem _ (U.smul_mem _ (Submodule.subset_span ⟨hv0, χ, hχ⟩))
          rw [← hST_eq, hx _ hST_mem, mul_zero]
    have hbot_ne : (⊥ : Submodule ℂ U_perp) ≠ ⊤ := by
      intro h; apply hU_perp_ne; rw [Submodule.eq_bot_iff]; intro x hx
      have hx' : (⟨x, hx⟩ : U_perp) ∈ (⊤ : Submodule ℂ U_perp) := trivial
      rw [← h, Submodule.mem_bot] at hx'
      exact congrArg Subtype.val hx'
    obtain ⟨χ, -, e, he_mem, he_ne, he_eig⟩ :=
      New.exists_eigenvector_of_commute Op hU_perp_stab (fun m n x _ ↦ hOp_comm m n x) hbot_ne
    have he_U : e ∈ U := Submodule.subset_span ⟨he_ne, χ, he_eig⟩
    have hzero : weightPetersson D k w_wt K₀ e.1.1 e.1.1 = 0 := he_mem e he_U
    have hpos : 0 < (weightPetersson D k w_wt K₀ e.1.1 e.1.1).re :=
      weightPetersson_self_pos D hdef k w_wt K₀ hK₀_open hK₀_cpt e.1.2
        (fun h0 ↦ he_ne (Subtype.ext (Subtype.ext h0)))
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let g₀V : V := ⟨⟨g₀, hg₀.1⟩, hg₀.2⟩
  have hg₀U : g₀V ∈ U := by rw [hU_top]; trivial
  have hmap := Submodule.apply_mem_span_image_of_mem_span
    (f := (Submodule.subtype (DefiniteQuatForms D w_wt K₀)).comp (Submodule.subtype V)) hg₀U
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨v, ⟨hv0, χ, hχ⟩, rfl⟩
  refine ⟨⟨v.1.2, v.2⟩, fun h0 ↦ hv0 (Subtype.ext (Subtype.ext h0)),
    fun wn ↦ if h : wn ≠ v₀ ∧ wn ∉ S then χ (true, ⟨wn, h⟩) else 0,
    fun wn ↦ if h : wn ≠ v₀ ∧ wn ∉ S then χ (false, ⟨wn, h⟩) else 0,
    fun wn hwv hwS ↦ ?_, fun wn hwv hwS ↦ ?_⟩
  · have hT := congrArg (fun x : V ↦ x.1.1) (hχ (true, ⟨wn, ⟨hwv, hwS⟩⟩))
    simpa [Op, OpT, hwv, hwS, ↓reduceDIte] using hT
  · have hS := congrArg (fun x : V ↦ x.1.1) (hχ (false, ⟨wn, ⟨hwv, hwS⟩⟩))
    simpa [Op, OpS, z_of, hwv, hwS, ↓reduceDIte] using hS

omit [IsTotallyReal F] in
lemma quatPadicModel_zero' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ)) :
    quatPadicModel D ℓ w₀ w M 0 = 0 := by
  ext ⟨g, i⟩
  simp only [quatPadicModel, Pi.zero_apply, map_zero]
  change (M *ᵥ quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *ᵥ
    (0 : QuatWeightIdx F w → PadicAlgCl ℓ)) i = 0
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero]; rfl

omit [IsTotallyReal F] in
lemma quatPadicModel_add' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ))
    (f₁ f₂ : DefiniteQuatFn D w) :
    quatPadicModel D ℓ w₀ w M (f₁ + f₂) =
      quatPadicModel D ℓ w₀ w M f₁ + quatPadicModel D ℓ w₀ w M f₂ := by
  ext ⟨g, i⟩
  simp only [quatPadicModel, Pi.add_apply, map_add]
  change (M *ᵥ quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *ᵥ
    ((fun j ↦ New.ιℓ (f₁ g j)) + (fun j ↦ New.ιℓ (f₂ g j)))) i = _
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]

omit [IsTotallyReal F] in
lemma quatPadicModel_smul' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ))
    (c : ℂ) (f : DefiniteQuatFn D w) :
    quatPadicModel D ℓ w₀ w M (c • f) = New.ιℓ c • quatPadicModel D ℓ w₀ w M f := by
  ext ⟨g, i⟩
  simp only [quatPadicModel, Pi.smul_apply, smul_eq_mul, map_mul]
  change (M *ᵥ quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *ᵥ
    (New.ιℓ c • fun j ↦ New.ιℓ (f g j))) i = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

omit [IsTotallyReal F] in
lemma quatPadicModel_one_ne_zero' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ : QuatWeight F) {f : DefiniteQuatFn D w₀} (hf : f ≠ 0) :
    quatPadicModel D ℓ w₀ w₀ 1 f ≠ 0 := by
  intro h0
  apply hf
  ext g i
  have hvec : quatPadicWeightMatrix ℓ w₀ (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *ᵥ
      (fun j ↦ New.ιℓ (f g j)) = 0 := by
    ext j
    have hj := congrFun h0 (g, j)
    simpa [quatPadicModel, Matrix.one_mulVec] using hj
  have hmul := congrArg
    (quatPadicWeightMatrix ℓ w₀ (fun τ ↦ quatPadicComponent D ℓ τ g) *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, ← quatPadicWeightMatrix_mul'] at hmul
  have hone : quatPadicWeightMatrix ℓ w₀ (fun τ ↦ quatPadicComponent D ℓ τ g *
      (quatPadicComponent D ℓ τ g)⁻¹) = 1 := by
    simp only [mul_inv_cancel, quatPadicWeightMatrix_one']
  rw [hone, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact New.ιℓ.injective (by simpa using congrFun hmul i)

end EigenformSpan

end Lib.HilbertGalois.QWC
