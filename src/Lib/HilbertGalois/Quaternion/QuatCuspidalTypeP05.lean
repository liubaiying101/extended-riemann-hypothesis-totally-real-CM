module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP05Aux
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP02
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP04
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Construction of projectively neat level `(K', K₀, ω, m, f_D')` at `v₀` for ANY open compact `K`
(no `v₀ ∉ S` assumption required!): extracts a nonzero `Z_{v₀}(𝓞)`-eigenform `f_D'` with the EXACT
same `T_w, S_w` eigenvalues for all `w ≠ v₀, w ∉ S`, smooth character `ω : (New.LocInt v₀)ˣ →* ℂˣ`
trivial on `1 + ϖ^{m+1} 𝓞_{v₀}`, matching `N_{F/ℚ}` on `D.centerUnitsIn K'`, and `K' = K_away × GL₂(𝓞_{v₀})`,
`K₀ = K_away × localCongruence v₀ m ≤ K'`. -/
theorem exists_quat_cuspidal_level (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k) (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w)) (v₀ : New.FinPlace F)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (K' K₀ : Subgroup D.QuatAdelic)
      (f_D' : DefiniteQuatFn D (QuatWeight.parallel k)),
      quatNeatDepth v₀ ≤ m ∧
      (∀ u : (New.LocInt v₀)ˣ,
        Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀) ∧
      (∀ u ∈ K', u ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      f_D' ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀ ∧ f_D' ≠ 0 ∧
      (∀ u ∈ K', D.evalAt v₀ u = 1 → ∀ g : D.QuatAdelic, f_D' (g * u) = f_D' g) ∧
      (∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
        f_D' (g * D.singleQuatUnit v₀ (Units.map (φ v₀).symm.toMonoidHom
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
        (ω u : ℂ) • f_D' g) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ f_D' = a_T w • f_D') ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
        quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D' =
          a_S w • f_D') := by
  classical
  let _ := heven
  let _ := isTopologicalRing_adelicRing D
  obtain ⟨m, K', K₀, hm_neat, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le, hK₀_le_K,
    hneat, hK'_away, hK₀_char, hmax_v₀, hmax_K₀, hK'_decomp⟩ :=
    exists_projNeat_subgroups D hdef φ K hopen hcpt S hmax v₀
  -- Subspace `W` of `DefiniteQuatForms D (parallel k) K₀` with exact `(T_w, S_w)` eigenvalues
  let W : Submodule ℂ (DefiniteQuatFn D (QuatWeight.parallel k)) :=
    DefiniteQuatForms D (QuatWeight.parallel k) K₀ ⊓
      (⨅ (w : New.FinPlace F) (_ : w ≠ v₀) (_ : w ∉ S),
        LinearMap.ker (quatHeckeT D w (φ w) K₀ - a_T w • LinearMap.id)) ⊓
      (⨅ (w : New.FinPlace F) (_ : w ≠ v₀) (_ : w ∉ S),
        LinearMap.ker (quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) -
          a_S w • LinearMap.id))
  have hf_K₀ : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀ :=
    ⟨hf.1, hf.2.1, fun u hu g ↦ hf.2.2 u (hK₀_le_K hu) g⟩
  have hf_W : f_D ∈ W := by
    refine ⟨⟨hf_K₀, ?_⟩, ?_⟩
    · simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      intro w hwv hwS
      have h1 := quatHeckeT_eq_of_isMaximalCompactAt D w (φ w) K hopen hcpt (hmax w hwS) hf.2.2
      have h2 := quatHeckeT_eq_of_isMaximalCompactAt D w (φ w) K₀ hK₀_open hK₀_cpt
        (hmax_K₀ w hwv hwS) hf_K₀.2.2
      have heq : quatHeckeT D w (φ w) K₀ f_D = quatHeckeT D w (φ w) K f_D := by
        ext g idx; exact congrFun ((h2 g).trans (h1 g).symm) idx
      rw [heq, hT w hwS]
    · simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      intro w hwv hwS
      exact hS w hwS
  have _ : FiniteDimensional ℂ (DefiniteQuatForms D (QuatWeight.parallel k) K₀) :=
    finiteDimensional_definiteQuatForms D hdef _ K₀ hK₀_open
  have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  have _ : Nontrivial W := ⟨⟨⟨f_D, hf_W⟩, 0, fun h ↦ hf0 (congrArg Subtype.val h)⟩⟩
  let z_v₀ : (New.LocInt v₀)ˣ →* D.QuatAdelic :=
    (D.singleQuatUnit v₀).comp ((Units.map (φ v₀).symm.toMonoidHom).comp
      ((Matrix.GeneralLinearGroup.scalar (Fin 2)).comp
        (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom)))
  have hz_cent (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic) : g * z_v₀ u = z_v₀ u * g :=
    quatAdelic_ext' fun w ↦ by
      simp only [map_mul]
      by_cases hw : w = v₀
      · rw [hw]
        have hev : D.evalAt v₀ (z_v₀ u) =
            Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom
              (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) := by
          apply Units.ext
          simp only [z_v₀, MonoidHom.comp_apply, evalAt_singleQuatUnit_self', Units.coe_map]
          change ((φ v₀).symm (Matrix.scalar (Fin 2) (u : New.LocField v₀))) =
            algebraMap (New.LocField v₀) (D.atFinPlace v₀) (u : New.LocField v₀)
          rw [show (Matrix.scalar (Fin 2) (u : New.LocField v₀)) =
              algebraMap (New.LocField v₀) (Matrix (Fin 2) (Fin 2) (New.LocField v₀)) (u : New.LocField v₀) by
            ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, hij]]
          exact (φ v₀).symm.commutes _
        apply Units.ext
        change (D.evalAt v₀ g : D.atFinPlace v₀) * (D.evalAt v₀ (z_v₀ u) : D.atFinPlace v₀) =
          (D.evalAt v₀ (z_v₀ u) : D.atFinPlace v₀) * (D.evalAt v₀ g : D.atFinPlace v₀)
        rw [hev]
        exact (Algebra.commutes _ _).symm
      · simp [z_v₀, evalAt_singleQuatUnit_ne' hw]
  let U_m : Subgroup (New.LocInt v₀)ˣ :=
    { carrier := {u | Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change Valued.v (((a * b : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1) ≤ _
        rw [Units.val_mul, MulMemClass.coe_mul,
          show (a : New.LocField v₀) * (b : New.LocField v₀) - 1 =
            ((a : New.LocField v₀) - 1) * (b : New.LocField v₀) + ((b : New.LocField v₀) - 1) by ring]
        have hmul_b : Valued.v (((a : New.LocField v₀) - 1) * (b : New.LocField v₀)) ≤
            WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          rw [map_mul]
          exact (mul_le_of_le_one_right' (New.mem_LocInt.mp b.1.property)).trans ha
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hmul_b hb)
      inv_mem' := by
        intro a ha
        change Valued.v (((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1) ≤ _
        have h_inv : ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * (a : New.LocField v₀) = 1 := by
          have h1 : (a⁻¹ : (New.LocInt v₀)ˣ) * a = 1 := inv_mul_cancel a
          have h2 := congrArg (fun x : (New.LocInt v₀)ˣ ↦ (x : New.LocField v₀)) h1
          rw [Units.val_mul, MulMemClass.coe_mul, Units.val_one, OneMemClass.coe_one] at h2
          exact h2
        rw [show ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1 =
            -((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * ((a : New.LocField v₀) - 1) by
          linear_combination h_inv]
        rw [map_mul, Valuation.map_neg]
        exact (mul_le_of_le_one_left' (New.mem_LocInt.mp a⁻¹.1.property)).trans ha }
  have hz_mem_K₀ (u : (New.LocInt v₀)ˣ) : z_v₀ u ∈ K₀ ↔ u ∈ U_m := by
    have hz_K' : z_v₀ u ∈ K' := by
      let gM : GL (Fin 2) (New.LocInt v₀) := Matrix.GeneralLinearGroup.scalar (Fin 2) u
      have hgM : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) gM =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) := by
        apply Units.ext; ext i j
        by_cases hij : i = j <;> simp [gM, Matrix.scalar_apply, hij]
      simpa [z_v₀, hgM] using hmax_v₀.1 gM
    rw [hK₀_char _ hz_K']
    have hψz : Units.map (φ v₀).toMonoidHom (D.evalAt v₀ (z_v₀ u)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) :=
      Units.ext <| by simp [z_v₀, evalAt_singleQuatUnit_self']
    rw [hψz, New.mem_localCongruence]
    constructor
    · intro h
      have h00 := h.2 0 0
      simp [Matrix.scalar_apply] at h00
      rw [← WithZero.exp_add, show (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega] at h00
      exact h00
    · intro hu
      have hu_inv_mem : ((u : New.LocField v₀))⁻¹ ∈ New.LocInt v₀ := by
        have h_inv_eq : ((u : New.LocField v₀))⁻¹ = ((u⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) :=
          inv_eq_of_mul_eq_one_right (by
            have h1 : (u : (New.LocInt v₀)ˣ) * u⁻¹ = 1 := mul_inv_cancel u
            have h2 := congrArg (fun x : (New.LocInt v₀)ˣ ↦ (x : New.LocField v₀)) h1
            rwa [Units.val_mul, MulMemClass.coe_mul, Units.val_one, OneMemClass.coe_one] at h2)
        rw [h_inv_eq]; exact u⁻¹.1.property
      refine ⟨?_, fun a b ↦ ?_⟩
      · refine New.mem_intGL.mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · by_cases hij : i = j
          · subst hij
            change ((Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) :
                Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i i) ∈ (New.LocInt v₀).toSubring
            simp [Matrix.scalar_apply]
          · change ((Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) :
                Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j) ∈ (New.LocInt v₀).toSubring
            simp [Matrix.scalar_apply, hij]
        · by_cases hij : i = j
          · subst hij
            change ((Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)⁻¹ :
                Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i i) ∈ (New.LocInt v₀).toSubring
            simp [← map_inv, Matrix.scalar_apply]
            exact hu_inv_mem
          · simp [← map_inv, Matrix.scalar_apply, hij]
      · by_cases hab : a = b
        · subst hab
          have hu' : Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-1) * WithZero.exp (-(m : ℤ)) := by
            rw [← WithZero.exp_add, show (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
            exact hu
          simpa [Matrix.scalar_apply] using hu'
        · simp [Matrix.scalar_apply, hab]
  let scInt : (New.LocInt v₀)ˣ →* New.localIntGL (Fin 2) v₀ :=
    { toFun u := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u),
        New.mem_intGL.mpr ⟨fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simp [Matrix.scalar_apply]
          · simp [Matrix.scalar_apply, hij],
        fun i j ↦ by
          by_cases hij : i = j
          · subst hij
            simp [← map_inv, Matrix.scalar_apply]
            have h_inv_eq : ((u : New.LocField v₀))⁻¹ = ((u⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) :=
              inv_eq_of_mul_eq_one_right (by
                have h1 : (u : (New.LocInt v₀)ˣ) * u⁻¹ = 1 := mul_inv_cancel u
                have h2 := congrArg (fun x : (New.LocInt v₀)ˣ ↦ (x : New.LocField v₀)) h1
                rwa [Units.val_mul, MulMemClass.coe_mul, Units.val_one, OneMemClass.coe_one] at h2)
            rw [h_inv_eq]; exact u⁻¹.1.property
          · simp [← map_inv, Matrix.scalar_apply, hij]⟩⟩
      map_one' := Subtype.ext (Units.ext <| by ext i j; simp)
      map_mul' a b := Subtype.ext (Units.ext <| by ext i j; by_cases hij : i = j <;>
        simp [Matrix.scalar_apply, hij]) }
  let H_m_int : Subgroup (New.localIntGL (Fin 2) v₀) :=
    (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)
  have hsc_inj : Function.Injective (fun q : (New.LocInt v₀)ˣ ⧸ U_m ↦
      QuotientGroup.mk (s := H_m_int) (scInt q.out)) := by
    intro q₁ q₂ hq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← map_inv, ← map_mul, New.mem_localCongruence] at hq
    let u_q : (New.LocInt v₀)ˣ := q₁.out⁻¹ * q₂.out
    have h00 : Valued.v (((((scInt u_q : GL (Fin 2) (New.LocField v₀)) :
        Matrix (Fin 2) (Fin 2) (New.LocField v₀)) - 1) 0 0)) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
      hq.2 0 0
    have h00_sub : ((((scInt u_q : GL (Fin 2) (New.LocField v₀)) :
        Matrix (Fin 2) (Fin 2) (New.LocField v₀)) - 1) 0 0) = (u_q : New.LocField v₀) - 1 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      simp [scInt, Matrix.scalar_apply]
    rw [h00_sub] at h00
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.mpr h00
  have _ : Finite (New.localIntGL (Fin 2) v₀ ⧸ H_m_int) :=
    Subgroup.quotient_finite_of_isOpen _ (New.isOpen_localCongruence.preimage continuous_subtypeVal)
  have _ : Finite ((New.LocInt v₀)ˣ ⧸ U_m) := Finite.of_injective _ hsc_inj
  let _ : Fintype ((New.LocInt v₀)ˣ ⧸ U_m) := Fintype.ofFinite _
  have hR_pres (u : (New.LocInt v₀)ˣ) (f : DefiniteQuatFn D (QuatWeight.parallel k)) (hfW : f ∈ W) :
      quatRightTranslate (z_v₀ u) f ∈ W := by
    have hfK : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀ := hfW.1.1
    have hK₀_inv : quatRightTranslate (z_v₀ u) f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀ := by
      refine ⟨hfK.1.comp_continuous (continuous_mul_const _), fun γ g ↦ ?_, fun k₀ hk₀ g ↦ ?_⟩
      · change f ((D.diagEmb γ * g) * z_v₀ u) = _
        rw [mul_assoc, hfK.2.1 γ (g * z_v₀ u)]; rfl
      · change f ((g * k₀) * z_v₀ u) = f (g * z_v₀ u)
        rw [mul_assoc, hz_cent u k₀, ← mul_assoc, hfK.2.2 k₀ hk₀ (g * z_v₀ u)]
    have hcomm_op (h : D.QuatAdelic) (f₁ : DefiniteQuatFn D (QuatWeight.parallel k)) :
        quatRightTranslate (z_v₀ u) (quatRightTranslate h f₁) =
          quatRightTranslate h (quatRightTranslate (z_v₀ u) f₁) := by
      ext g idx; change f₁ ((g * z_v₀ u) * h) idx = f₁ ((g * h) * z_v₀ u) idx
      rw [mul_assoc, mul_assoc, hz_cent u h]
    refine ⟨⟨hK₀_inv, ?_⟩, ?_⟩
    · dsimp only [W] at hfW ⊢
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfW
      simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      intro w hwv hwS
      have hT_comm : quatHeckeT D w (φ w) K₀ (quatRightTranslate (z_v₀ u) f) =
          quatRightTranslate (z_v₀ u) (quatHeckeT D w (φ w) K₀ f) := by
        ext g idx
        have hfin : Finite (DoubleCoset.DecompQuotient K₀ K₀ (D.diagAtPlace w (φ w) (New.uniformizer w) 1)) :=
          finite_decompQuotient_quat hK₀_open hK₀_cpt _
        have _ : Fintype (DoubleCoset.DecompQuotient K₀ K₀ (D.diagAtPlace w (φ w) (New.uniformizer w) 1)) :=
          Fintype.ofFinite _
        simp only [quatHeckeT, quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
          Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [mul_assoc, hz_cent]
      rw [hT_comm, hfW.1.2 w hwv hwS, map_smul]
    · dsimp only [W] at hfW ⊢
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfW
      simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      intro w hwv hwS
      rw [← hcomm_op, hfW.2 w hwv hwS, map_smul]
  let n_G : ℕ := Fintype.card ((New.LocInt v₀)ˣ ⧸ U_m)
  let e_G : ((New.LocInt v₀)ˣ ⧸ U_m) ≃ Fin n_G := (Fintype.equivFin _).trans (Equiv.refl _)
  let T_op : Fin n_G → (W →ₗ[ℂ] W) := fun i ↦
    (quatRightTranslate (z_v₀ (e_G.symm i).out)).restrict (hR_pres (e_G.symm i).out)
  have hT_comm (i j : Fin n_G) : Commute (T_op i) (T_op j) := LinearMap.ext fun f ↦ Subtype.ext <| by
    ext g idx
    simp only [T_op, mul_apply_eq_comp, LinearMap.restrict_apply,
      quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_assoc, mul_assoc, hz_cent (e_G.symm i).out (z_v₀ (e_G.symm j).out)]
  obtain ⟨f_sub, μ_fin, hf_sub_ne, hf_eig⟩ := exists_simultaneous_eigenvector n_G T_op hT_comm
  let f_D' : DefiniteQuatFn D (QuatWeight.parallel k) := f_sub.1
  have hf_D'_ne : f_D' ≠ 0 := fun h0 ↦ hf_sub_ne (Subtype.ext h0)
  have hR_quot (u : (New.LocInt v₀)ˣ) :
      quatRightTranslate (z_v₀ u) f_D' = μ_fin (e_G (QuotientGroup.mk u)) • f_D' := by
    let q : (New.LocInt v₀)ˣ ⧸ U_m := QuotientGroup.mk u
    have hrel : q.out⁻¹ * u ∈ U_m := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    have hz_eq : z_v₀ u = z_v₀ q.out * z_v₀ (q.out⁻¹ * u) := by rw [← map_mul, mul_inv_cancel_left]
    have hinv : quatRightTranslate (z_v₀ u) f_D' = quatRightTranslate (z_v₀ q.out) f_D' := by
      ext g idx
      dsimp only [f_D']
      change f_sub.1 (g * z_v₀ u) idx = f_sub.1 (g * z_v₀ q.out) idx
      rw [hz_eq, ← mul_assoc, f_sub.2.1.1.2.2 _ ((hz_mem_K₀ _).mpr hrel) (g * z_v₀ q.out)]
    rw [hinv]
    have heq := congrArg Subtype.val (hf_eig (e_G q))
    simpa [T_op, e_G.symm_apply_apply] using heq
  let μ_val (u : (New.LocInt v₀)ˣ) : ℂ := μ_fin (e_G (QuotientGroup.mk u))
  have hμ_one : μ_val 1 = 1 := by
    have h1 : (1 : ℂ) • f_D' = μ_val 1 • f_D' := by
      have hq1 := hR_quot 1
      have h1_op : quatRightTranslate (z_v₀ 1) f_D' = f_D' := by
        ext g idx; simp [quatRightTranslate]
      rw [h1_op] at hq1
      rw [one_smul]; exact hq1
    exact (smul_left_injective ℂ hf_D'_ne h1).symm
  have hμ_mul (a b : (New.LocInt v₀)ˣ) : μ_val (a * b) = μ_val a * μ_val b := by
    have h1 : μ_val (a * b) • f_D' = (μ_val a * μ_val b) • f_D' := by
      calc μ_val (a * b) • f_D' = quatRightTranslate (z_v₀ (a * b)) f_D' := (hR_quot (a * b)).symm
        _ = quatRightTranslate (z_v₀ b) (quatRightTranslate (z_v₀ a) f_D') := by
            ext g idx
            simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_assoc,
              hz_cent a (z_v₀ b)]
        _ = (μ_val a * μ_val b) • f_D' := by rw [hR_quot a, map_smul, hR_quot b, smul_smul]
    exact smul_left_injective ℂ hf_D'_ne h1
  have hμ_ne (u : (New.LocInt v₀)ˣ) : μ_val u ≠ 0 := fun h0 ↦ by
    have h1 := hμ_mul u u⁻¹
    rw [mul_inv_cancel, hμ_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  let ω : (New.LocInt v₀)ˣ →* ℂˣ :=
    { toFun u := Units.mk0 (μ_val u) (hμ_ne u)
      map_one' := Units.ext hμ_one
      map_mul' a b := Units.ext (hμ_mul a b) }
  have hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1 := by
    intro u hu
    apply Units.ext
    change μ_val u = 1
    have h1 : μ_val u • f_D' = (1 : ℂ) • f_D' := by
      rw [← hR_quot u, one_smul]
      ext g idx
      exact congrFun (f_sub.2.1.1.2.2 (z_v₀ u) ((hz_mem_K₀ u).mpr hu) g) idx
    exact smul_left_injective ℂ hf_D'_ne h1
  have hcent_match (a : Fˣ) (ha : D.centerUnitsHom a ∈ D.centerUnitsIn K') :
      ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) :=
    qct_centerUnits_match k hk_odd hk3 D φ v₀ K' K₀ hK'_cpt hK'_away hK'_decomp ω f_D' f_sub.2.1.1
      hf_D'_ne (fun u g ↦ congrFun (hR_quot u) g) a ha
  refine ⟨ω, m, K', K₀, f_D', hm_neat, hω_triv, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le,
    hneat, hK'_away, hK₀_char, hmax_v₀, hmax_K₀, hcent_match, f_sub.2.1.1, hf_D'_ne,
    fun u hu h1 g ↦ f_sub.2.1.1.2.2 u (hK'_away u hu h1) g,
    fun u g ↦ congrFun (hR_quot u) g, ?_, ?_⟩
  · intro w hwv hwS
    have hm_ker := f_sub.2.1.2
    simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hm_ker
    exact hm_ker w hwv hwS
  · intro w hwv hwS
    have hm_ker := f_sub.2.2
    simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hm_ker
    exact hm_ker w hwv hwS

end Lib.HilbertGalois.QCT
