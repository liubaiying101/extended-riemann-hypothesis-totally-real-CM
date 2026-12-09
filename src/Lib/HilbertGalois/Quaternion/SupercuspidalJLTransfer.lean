module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteProjNeatTrace
public import Lib.HilbertGalois.Quaternion.IndefTraceFormula
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeTransfer
public import Lib.HilbertGalois.Quaternion.TraceEigensystemTransfer

/-!
# Supercuspidal JL transfer from definite `D_∞` to indefinite `D_{v₀}` at `{τ₀, v₀}`

Transfers any nonzero simultaneous `{T_w, S_w}_{w ∉ S ∪ {v₀}}`-eigenform `g` satisfying
`IsSupercuspidalForm` on `D_∞` (general weight `w`, `3 ≤ w.k τ₀`, `∀ τ, 2 ≤ w.k τ`,
`2 detPow + k = k₀` odd) to a nonzero simultaneous eigenform `f_indef` on `D_{v₀}` via
`DefiniteProjNeatTrace`, `IndefTraceFormula`, `IsLocalSupercuspidalPair`, and the `q*`-avoiding
central-term-free `B_{q*}` eigensystem transfer.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Supercuspidal JL Transfer `D_∞ → D_{v₀}` at `{τ₀, v₀}`**: transfers any nonzero simultaneous
`{T_w, S_w}_{w ∉ S ∪ {v₀}}`-eigenform `g` satisfying `IsSupercuspidalForm` on `D_∞` (general weight
`w`, `3 ≤ w.k τ₀`, `∀ τ, 2 ≤ w.k τ`, `2 detPow + k = k₀` odd) to a nonzero simultaneous eigenform
`f_indef ∈ IndefQuatForms D_{v₀} τ₀ hsplit₀ w K_indef` with `K_indef ≤ D_{v₀}.adelicOrderUnits 𝒪₀`
and `IsMaximalCompactAt` outside `S ∪ {v₀}`. -/
theorem exists_indef_transfer_of_definite_cuspidalType
    (hF : 2 ≤ Module.finrank ℚ F) (k : ℕ) (hk_odd : Odd k) (hk : 3 ≤ k)
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : D_v₀.ramFinPlaces = {v₀})
    (𝒪₀ : D_v₀.QuatOrder) (h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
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
    (hproj : IsQuatTestFn D_inf K₀ (localProjTestFn D_inf v₀ (φ_inf v₀) K' c_idemp f_GL2))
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
          (f_indef z) = a_S w_p • f_indef z) :=
  SJL.exists_indef_transfer_of_definite_cuspidalType_impl hF k hk_odd hk D_inf hdef φ_inf τ₀ v₀
    D_v₀ hsplit₀ hcurve hram 𝒪₀ h𝒪₀ φ_indef halign S ω m c_idemp f_GL2 f_Div hpair hm hω_triv K' K₀
    hK'_open hK'_cpt hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ hmax hcent hproj w hw
    hw₀ hconst g hg hg0 a_T a_S hT hS

end Lib.HilbertGalois
