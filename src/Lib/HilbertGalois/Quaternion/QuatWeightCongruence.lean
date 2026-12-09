module

public import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteWeightInner
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatCuspidalType
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
public import Lib.HilbertGalois.Quaternion.QuatWeightRep
public import TauCeti.Topology.ContinuousMap.UltrametricStoneWeierstrass
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP07
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP12

/-!
# Definite quaternionic weight congruences to local supercuspidal types at `v₀ ∣ ℓ`

Proves the definite quaternionic ultrametric Stone–Weierstrass approximation theorem
`quatPadicModel_mem_uniformClosure` (using `transporterLinearMap` + the `PGL₂`-separating
multiplier algebra `Sym^{2n} ⊗ det^{-n}` with exact `ω`-compatibility on `Z_{v₀}(𝓞)`) and extracts
the `New.IsApproximatingMonoid` of supercuspidal eigenforms (`exists_definite_cuspidalType_approx`)
for Field 3 (`definite_to_indefinite_congruence`), valid for ALL primes `ℓ` (including `ℓ = 2`) and
ALL open compact levels `K` (including `v₀ ∈ S`).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Definite quaternionic ultrametric Stone–Weierstrass weight approximation onto the
`IsSupercuspidalForm` subspace using exact `ω`-compatibility on `Z_{v₀}(𝓞)` and `D.centerUnitsIn K'`. -/
theorem quatPadicModel_mem_uniformClosure
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (v₀ : New.FinPlace F) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hc_ne : c_idemp ≠ 0) (hf1_ne : f_GL2 1 ≠ 0)
    (hsupp : ∀ g, f_GL2 g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (hconj : ∀ g₀ ∈ New.localIntGL (Fin 2) v₀, ∀ g, f_GL2 (g₀⁻¹ * g * g₀) = f_GL2 g)
    (hcent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
      f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
        ((ω u)⁻¹ : ℂ) * f_GL2 g)
    (hidemp : ∀ g : GL (Fin 2) (New.LocField v₀),
      c_idemp * (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g)) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀)
    (hcent : ∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
      ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (T : Set (InfinitePlace F)) (hT_v₀ : ∃ τ ∈ T, New.inducedPrime (p := ℓ) τ.embedding = v₀)
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀)
    (h_fix : ∀ d ∈ K', (∀ τ ∈ T, quatPadicComponent D ℓ τ d = 1) →
      ∀ g : D.QuatAdelic, f (g * d) = f g)
    (h_cent_f : ∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
      f (g * D.singleQuatUnit v₀ (Units.map φ_v₀.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
      (ω u : ℂ) • f g)
    (S_span : Set (D.QuatAdelic × QuatWeightIdx F (QuatWeight.parallel k) → PadicAlgCl ℓ))
    (hS : ∀ (w : QuatWeight F),
      (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
      (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
      (∀ τ : InfinitePlace F, τ ∉ T → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ (φ : DefiniteQuatFn D w), IsSupercuspidalForm D w K' K₀ v₀ φ_v₀ c_idemp f_GL2 φ →
      ∀ (M : Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w) (PadicAlgCl ℓ)),
        (∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ), (∀ τ ∈ T, z τ = 1) →
          quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * M *
            quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹) = M) →
        quatPadicModel D ℓ (QuatWeight.parallel k) w M φ ∈ Submodule.span (PadicAlgCl ℓ) S_span) :
    quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f ∈
      New.uniformClosure S_span := by
  exact QWC.quatPadicModel_mem_uniformClosure ℓ D hdef v₀ hv₀ φ_v₀ k hk_odd hk3 ω m c_idemp f_GL2 hc_ne hf1_ne hsupp hbiinv hconj hcent_gl2 hidemp K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ hcent T hT_v₀ f hf h_fix h_cent_f S_span hS

/-- Approximating monoid of definite supercuspidal eigenforms at `v₀ ∣ ℓ` (`v₀ ≠ u`), for ALL
primes `ℓ` (including `ℓ = 2`) and ALL open compact levels `K` (including `v₀ ∈ S`). -/
theorem exists_definite_cuspidalType_approx
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hF : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk : 3 ≤ k)
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w))
    (u v₀ : New.FinPlace F) (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder) (h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
    (hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
      (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
      (K' K₀ : Subgroup D.QuatAdelic)
      (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η_r : Set.Ioi (0 : ℝ)) → Fin (s η_r) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → PadicAlgCl ℓ)))
      (w_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → QuatWeight F)
      (g_i : ∀ i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r), DefiniteQuatFn D (w_i i))
      (a_T_i a_S_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → New.FinPlace F → ℂ),
      IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div ∧
      quatNeatDepth v₀ ≤ m ∧
      (∀ u_v : (New.LocInt v₀)ˣ,
        Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u_k ∈ K', D.evalAt v₀ u_k = 1 → u_k ∈ K₀) ∧
      (∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      IsQuatTestFn D K₀ (localProjTestFn D v₀ (φ v₀) K' c_idemp f_GL2) ∧
      New.IsApproximatingMonoid s c N ∧ (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i, (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        (∀ τ : InfinitePlace F, (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
        IsSupercuspidalForm D (w_i i) K' K₀ v₀ (φ v₀) c_idemp f_GL2 (g_i i) ∧ g_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ (g_i i) = a_T_i i w • g_i i) ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
          quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) (g_i i) =
            a_S_i i w • g_i i)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      (u ∉ S →
        (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
        (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N)) := by
  exact QWC.exists_definite_cuspidalType_approx ℓ hF heven k hk_odd hk D hdef φ K hopen hcpt S hmax u v₀ hu hv₀ huv D_v₀ 𝒪₀ h𝒪₀ hram_v₀ f_D hf hf0 a_T a_S hT hS

/-- Universal version of `exists_definite_cuspidalType_approx` where `(c_idemp, f_GL2)` works for
every indefinite quaternion algebra ramified at `v₀`. -/
theorem exists_definite_cuspidalType_approx_univ
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hF : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk : 3 ≤ k)
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w))
    (u v₀ : New.FinPlace F) (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder) (h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
    (hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
      (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
      (K' K₀ : Subgroup D.QuatAdelic)
      (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η_r : Set.Ioi (0 : ℝ)) → Fin (s η_r) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → PadicAlgCl ℓ)))
      (w_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → QuatWeight F)
      (g_i : ∀ i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r), DefiniteQuatFn D (w_i i))
      (a_T_i a_S_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → New.FinPlace F → ℂ),
      IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div ∧
      (∀ (D₁ : QuatAlg F) (𝒪₁ : D₁.QuatOrder), D₁.IsMaximalOrder 𝒪₁ → ¬ D₁.IsSplitAtFinPlace v₀ →
        ∃ f_Div₁ : (D₁.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D₁ 𝒪₁ v₀ ω m c_idemp f_GL2 f_Div₁) ∧
      quatNeatDepth v₀ ≤ m ∧
      (∀ u_v : (New.LocInt v₀)ˣ,
        Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u_k ∈ K', D.evalAt v₀ u_k = 1 → u_k ∈ K₀) ∧
      (∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      IsQuatTestFn D K₀ (localProjTestFn D v₀ (φ v₀) K' c_idemp f_GL2) ∧
      New.IsApproximatingMonoid s c N ∧ (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i, (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        (∀ τ : InfinitePlace F, (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
        IsSupercuspidalForm D (w_i i) K' K₀ v₀ (φ v₀) c_idemp f_GL2 (g_i i) ∧ g_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ (g_i i) = a_T_i i w • g_i i) ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
          quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) (g_i i) =
            a_S_i i w • g_i i)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      (u ∉ S →
        (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
        (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N)) := by
  exact QWC.exists_definite_cuspidalType_approx_univ ℓ hF heven k hk_odd hk D hdef φ K hopen hcpt S hmax u v₀ hu hv₀ huv D_v₀ 𝒪₀ h𝒪₀ hram_v₀ f_D hf hf0 a_T a_S hT hS

end Lib.HilbertGalois
