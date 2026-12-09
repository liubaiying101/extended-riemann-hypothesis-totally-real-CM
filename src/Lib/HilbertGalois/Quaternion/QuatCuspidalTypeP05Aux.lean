module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP04
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP01
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP03
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Algebra.Group.Units

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_projNeat_subgroups (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w)) (v₀ : New.FinPlace F) :
    ∃ (m : ℕ) (K' K₀ : Subgroup D.QuatAdelic),
      quatNeatDepth v₀ ≤ m ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ K₀ ≤ K ∧
      (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀) ∧
      (∀ u ∈ K', u ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ g ∈ K', ∃ u_a ∈ K', D.evalAt v₀ u_a = 1 ∧
        ∃ h ∈ New.localIntGL (Fin 2) v₀,
          g = u_a * D.singleQuatUnit v₀ (Units.map (φ v₀).symm.toMonoidHom h)) := by
  classical
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : T2Space (D.atFinPlace v₀) :=
    (Topology.IsEmbedding.mk (Topology.IsInducing.induced _)
      (QuaternionAlgebra.equivTuple _ _ _).injective).t2Space
  obtain ⟨hφ_cont, hφ_symm_cont⟩ := continuous_algEquiv_mat D v₀ (φ v₀)
  let ψ₀ : D.QuatAdelic →* GL (Fin 2) (New.LocField v₀) :=
    (Units.map (φ v₀).toMonoidHom).comp (D.evalAt v₀)
  have hψ₀_cont : Continuous ψ₀ := (Continuous.units_map _ hφ_cont).comp (continuous_evalAt_quat D v₀)
  let ι₀ : GL (Fin 2) (New.LocField v₀) →* D.QuatAdelic :=
    (D.singleQuatUnit v₀).comp (Units.map (φ v₀).symm.toMonoidHom)
  have hι₀_cont : Continuous ι₀ :=
    (continuous_singleQuatUnit D v₀).comp (Continuous.units_map _ hφ_symm_cont)
  have hψ₀_ι₀ (h : GL (Fin 2) (New.LocField v₀)) : ψ₀ (ι₀ h) = h :=
    Units.ext <| by simp [ψ₀, ι₀, evalAt_singleQuatUnit_self']
  let K_2 : Subgroup D.QuatAdelic := K ⊓ (New.localIntGL (Fin 2) v₀).comap ψ₀
  have hK2_open : IsOpen (K_2 : Set D.QuatAdelic) :=
    hopen.inter ((New.isOpen_localIntGL v₀).preimage hψ₀_cont)
  have hK2_cpt : IsCompact (K_2 : Set D.QuatAdelic) :=
    hcpt.of_isClosed_subset (K_2.isClosed_of_isOpen hK2_open) inf_le_left
  let K_away : Subgroup D.QuatAdelic := K_2 ⊓ (D.evalAt v₀).ker
  have hKaway_closed : IsClosed (K_away : Set D.QuatAdelic) := by
    have : (K_away : Set D.QuatAdelic) = (K_2 : Set D.QuatAdelic) ∩ (D.evalAt v₀ ⁻¹' {1}) := rfl
    rw [this]
    exact (K_2.isClosed_of_isOpen hK2_open).inter
      (isClosed_singleton.preimage (continuous_evalAt_quat D v₀))
  have hKaway_cpt : IsCompact (K_away : Set D.QuatAdelic) :=
    hK2_cpt.of_isClosed_subset hKaway_closed inf_le_left
  obtain ⟨m₁, hm₁⟩ := (New.eventually_localCongruence_subset
    (hK2_open.preimage hι₀_cont |>.mem_nhds (by simp [K_2]))).exists
  let m : ℕ := max (quatNeatDepth v₀) m₁
  have hm_neat : quatNeatDepth v₀ ≤ m := le_max_left _ _
  have hm_m1 : m₁ ≤ m := le_max_right _ _
  have hcomm_away (u : D.QuatAdelic) (hu : u ∈ K_away) (h : GL (Fin 2) (New.LocField v₀)) :
      u * ι₀ h = ι₀ h * u := quatAdelic_ext' fun w ↦ by
    simp only [map_mul]
    by_cases hw : w = v₀
    · rw [hw]; simp [show D.evalAt v₀ u = 1 from hu.2]
    · simp [ι₀, evalAt_singleQuatUnit_ne' hw]
  let K' : Subgroup D.QuatAdelic :=
    { carrier := {g | ∃ u ∈ K_away, ∃ h ∈ New.localIntGL (Fin 2) v₀, g = u * ι₀ h}
      one_mem' := ⟨1, K_away.one_mem, 1, (New.localIntGL (Fin 2) v₀).one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, h₁, hh₁, rfl⟩ ⟨u₂, hu₂, h₂, hh₂, rfl⟩
        refine ⟨u₁ * u₂, K_away.mul_mem hu₁ hu₂, h₁ * h₂, (New.localIntGL (Fin 2) v₀).mul_mem hh₁ hh₂, ?_⟩
        calc (u₁ * ι₀ h₁) * (u₂ * ι₀ h₂) = u₁ * ((ι₀ h₁ * u₂) * ι₀ h₂) := by group
          _ = u₁ * ((u₂ * ι₀ h₁) * ι₀ h₂) := by rw [← hcomm_away u₂ hu₂ h₁]
          _ = u₁ * u₂ * (ι₀ h₁ * ι₀ h₂) := by group
          _ = u₁ * u₂ * ι₀ (h₁ * h₂) := by rw [map_mul]
      inv_mem' := by
        rintro _ ⟨u, hu, h, hh, rfl⟩
        refine ⟨u⁻¹, K_away.inv_mem hu, h⁻¹, (New.localIntGL (Fin 2) v₀).inv_mem hh, ?_⟩
        rw [_root_.mul_inv_rev, ← map_inv, ← hcomm_away u⁻¹ (K_away.inv_mem hu) h⁻¹] }
  let K₀ : Subgroup D.QuatAdelic := K_2 ⊓ (New.localCongruence (Fin 2) v₀ m).comap ψ₀
  have hK₀_open : IsOpen (K₀ : Set D.QuatAdelic) :=
    hK2_open.inter ((New.isOpen_localCongruence).preimage hψ₀_cont)
  have hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic) :=
    hK2_cpt.of_isClosed_subset (K₀.isClosed_of_isOpen hK₀_open) inf_le_left
  have hK₀_iff_away (g : D.QuatAdelic) :
      g ∈ K₀ ↔ ∃ u ∈ K_away, ∃ h ∈ New.localCongruence (Fin 2) v₀ m, g = u * ι₀ h := by
    constructor
    · intro hg
      let h := ψ₀ g
      have hh : h ∈ New.localCongruence (Fin 2) v₀ m := hg.2
      have hιh : ι₀ h ∈ K_2 := hm₁ (localCongruence_le_of_le v₀ hm_m1 hh)
      refine ⟨g * (ι₀ h)⁻¹, ⟨K_2.mul_mem hg.1 (K_2.inv_mem hιh), ?_⟩, h, hh, by group⟩
      change D.evalAt v₀ (g * (ι₀ h)⁻¹) = 1
      rw [map_mul, map_inv]
      have : D.evalAt v₀ (ι₀ h) = D.evalAt v₀ g := Units.ext <| by
        simp [ψ₀, ι₀, h, evalAt_singleQuatUnit_self']
      rw [this, mul_inv_cancel]
    · rintro ⟨u, hu, h, hh, rfl⟩
      have hιh : ι₀ h ∈ K_2 := hm₁ (localCongruence_le_of_le v₀ hm_m1 hh)
      refine ⟨K_2.mul_mem hu.1 hιh, ?_⟩
      change ψ₀ (u * ι₀ h) ∈ New.localCongruence (Fin 2) v₀ m
      rw [map_mul, show ψ₀ u = 1 from by simp [ψ₀, show D.evalAt v₀ u = 1 from hu.2], one_mul, hψ₀_ι₀]
      exact hh
  have hK₀_le : K₀ ≤ K' := fun g hg ↦ by
    obtain ⟨u, hu, h, hh, rfl⟩ := (hK₀_iff_away g).mp hg
    exact ⟨u, hu, h, hh.1, rfl⟩
  have hK₀_le_K : K₀ ≤ K := fun _ hg ↦ hg.1.1
  have hK'_open : IsOpen (K' : Set D.QuatAdelic) :=
    isOpen_iff_mem_nhds.mpr fun g hg ↦
      Filter.mem_of_superset ((isOpenMap_mul_left g _ hK₀_open).mem_nhds ⟨1, K₀.one_mem, mul_one g⟩)
        (by rintro _ ⟨u, hu, rfl⟩; exact K'.mul_mem hg (hK₀_le hu))
  have hK'_cpt : IsCompact (K' : Set D.QuatAdelic) := by
    have himg : (K' : Set D.QuatAdelic) =
        (fun p : D.QuatAdelic × GL (Fin 2) (New.LocField v₀) ↦ p.1 * ι₀ p.2) ''
          ((K_away : Set D.QuatAdelic) ×ˢ
            (New.localIntGL (Fin 2) v₀ : Set (GL (Fin 2) (New.LocField v₀)))) := by
      ext g
      simp only [Set.mem_image, Set.mem_prod, SetLike.mem_coe]
      constructor
      · rintro ⟨u, hu, h, hh, rfl⟩; exact ⟨(u, h), ⟨hu, hh⟩, rfl⟩
      · rintro ⟨⟨u, h⟩, ⟨hu, hh⟩, rfl⟩; exact ⟨u, hu, h, hh, rfl⟩
    rw [himg]
    exact (hKaway_cpt.prod (New.isCompact_localIntGL v₀)).image
      (continuous_fst.mul (hι₀_cont.comp continuous_snd))
  have hK₀_char (u : D.QuatAdelic) (hu : u ∈ K') :
      u ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m := by
    obtain ⟨u_a, hu_a, h, hh, rfl⟩ := hu
    have hψ : ψ₀ (u_a * ι₀ h) = h := by
      rw [map_mul, show ψ₀ u_a = 1 from by simp [ψ₀, show D.evalAt v₀ u_a = 1 from hu_a.2],
        one_mul, hψ₀_ι₀]
    change (u_a * ι₀ h ∈ K₀) ↔ ψ₀ (u_a * ι₀ h) ∈ New.localCongruence (Fin 2) v₀ m
    rw [hψ]
    exact ⟨fun hg ↦ by simpa [hψ] using hg.2,
      fun hm_h ↦ (hK₀_iff_away _).mpr ⟨u_a, hu_a, h, hm_h, rfl⟩⟩
  have hK'_away (u : D.QuatAdelic) (hu : u ∈ K') (h1 : D.evalAt v₀ u = 1) : u ∈ K₀ := by
    rw [hK₀_char u hu, h1, map_one]
    exact (New.localCongruence (Fin 2) v₀ m).one_mem
  have hmax_v₀ : IsMaximalCompactAt D K' v₀ (φ v₀) := by
    refine ⟨fun g ↦ ⟨1, K_away.one_mem, _, ⟨g, rfl⟩, ?_⟩, fun k hk ↦ ?_⟩
    · apply quatAdelic_ext'; intro w
      by_cases hw : w = v₀
      · subst hw
        simp only [one_mul, ι₀, MonoidHom.comp_apply, evalAt_singleQuatUnit_self']
        apply Units.ext; rfl
      · simp [ι₀, evalAt_singleQuatUnit_ne' hw]
    · obtain ⟨u_a, hu_a, h, hh, rfl⟩ := hk
      obtain ⟨g, hg⟩ := hh
      refine ⟨g, Units.ext ?_⟩
      have hψ : ψ₀ (u_a * ι₀ h) = h := by
        rw [map_mul, show ψ₀ u_a = 1 from by simp [ψ₀, show D.evalAt v₀ u_a = 1 from hu_a.2],
          one_mul, hψ₀_ι₀]
      have hg_map : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) g =
          Matrix.GeneralLinearGroup.map (New.LocInt v₀).toSubring.subtype g := rfl
      have hψ_map : Units.map (φ v₀).toMulEquiv.toMonoidHom (D.evalAt v₀ (u_a * ι₀ h)) =
          ψ₀ (u_a * ι₀ h) := rfl
      rw [hg_map, hψ_map]
      exact congrArg Units.val (hg.trans hψ.symm)
  have hmax_K₀ (w : New.FinPlace F) (hwv : w ≠ v₀) (hwS : w ∉ S) : IsMaximalCompactAt D K₀ w (φ w) := by
    refine ⟨fun g ↦ ?_, fun k hk ↦ (hmax w hwS).2 k hk.1.1⟩
    let u := D.singleQuatUnit w (Units.map (φ w).symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) g))
    have huK : u ∈ K := (hmax w hwS).1 g
    have hu_v₀ : D.evalAt v₀ u = 1 := evalAt_singleQuatUnit_ne' hwv.symm _
    have hu_K2 : u ∈ K_2 := ⟨huK, by simp [ψ₀, hu_v₀]⟩
    exact (hK₀_iff_away u).mpr ⟨u, ⟨hu_K2, hu_v₀⟩, 1, (New.localCongruence (Fin 2) v₀ m).one_mem, by simp⟩
  have hneat (g : D.QuatAdelic) : D.cosetStab K₀ g ≤ D.centerUnits := by
    intro γ hγ
    have _ : Finite (D.cosetStab K₀ g ⧸ (D.centerUnitsIn K₀).subgroupOf (D.cosetStab K₀ g)) :=
      finite_cosetStab_quot D hdef K₀ hK₀_open hK₀_cpt g
    let γ_sub : D.cosetStab K₀ g := ⟨γ, hγ⟩
    let qγ : D.cosetStab K₀ g ⧸ (D.centerUnitsIn K₀).subgroupOf (D.cosetStab K₀ g) :=
      QuotientGroup.mk γ_sub
    obtain ⟨N, hN_pos, hN_pow⟩ : ∃ N : ℕ, 0 < N ∧ γ ^ N ∈ D.centerUnits := by
      have hfin_q : IsOfFinOrder qγ := isOfFinOrder_of_finite qγ
      refine ⟨orderOf qγ, hfin_q.orderOf_pos, ?_⟩
      have h1 : qγ ^ orderOf qγ = 1 := pow_orderOf_eq_one qγ
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      exact h1.1
    obtain ⟨c, hc⟩ := hN_pow
    have hKg : g⁻¹ * D.diagEmb γ * g ∈ K₀ := by
      change D.diagEmb γ ∈ K₀.map (MulAut.conj g).toMonoidHom at hγ
      obtain ⟨u, hu, hueq⟩ := Subgroup.mem_map.mp hγ
      rwa [show g⁻¹ * D.diagEmb γ * g = u by rw [← hueq]; simp [MulAut.conj_apply]; group]
    let A := ψ₀ (g⁻¹ * D.diagEmb γ * g)
    have hA_mem : A ∈ New.localCongruence (Fin 2) v₀ m := hKg.2
    have hdiag_c : g * D.diagEmb (D.centerUnitsHom c) = D.diagEmb (D.centerUnitsHom c) * g :=
      Units.ext <| by
        have hval : (D.diagEmb (D.centerUnitsHom c) : D.AdelicRing) =
            algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) c.val) := by
          ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
        change (g : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom c) : D.AdelicRing) =
          (D.diagEmb (D.centerUnitsHom c) : D.AdelicRing) * (g : D.AdelicRing)
        rw [hval, Algebra.commutes]
    have hA_pow : (A.val : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) ^ N =
        Matrix.scalar (Fin 2) (algebraMap F (New.LocField v₀) c.1) := by
      have hpow_g : (g⁻¹ * D.diagEmb γ * g) ^ N = D.diagEmb (D.centerUnitsHom c) := by
        calc (g⁻¹ * D.diagEmb γ * g) ^ N
            = MulAut.conj g⁻¹ (D.diagEmb γ ^ N) := by rw [map_pow, MulAut.conj_apply, inv_inv]
          _ = MulAut.conj g⁻¹ (D.diagEmb (D.centerUnitsHom c)) := by rw [← map_pow, hc]
          _ = D.diagEmb (D.centerUnitsHom c) := by
                rw [MulAut.conj_apply, inv_inv, mul_assoc, ← hdiag_c, inv_mul_cancel_left]
      have hψ_pow := congrArg ψ₀ hpow_g
      rw [map_pow] at hψ_pow
      have hψ_c : (ψ₀ (D.diagEmb (D.centerUnitsHom c))).val =
          Matrix.scalar (Fin 2) (algebraMap F (New.LocField v₀) c.1) := by
        have hloc : (D.evalAt v₀ (D.diagEmb (D.centerUnitsHom c)) : D.atFinPlace v₀) =
            algebraMap (New.LocField v₀) (D.atFinPlace v₀) (algebraMap F (New.LocField v₀) c.1) :=
          QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F c.1 v₀) rfl rfl rfl
        change ((φ v₀) (D.evalAt v₀ (D.diagEmb (D.centerUnitsHom c)) : D.atFinPlace v₀)) = _
        rw [hloc, (φ v₀).commutes]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
      rw [← Units.val_pow_eq_pow_val, hψ_pow, hψ_c]
    obtain ⟨z, hz⟩ := projNeat_localCongruence v₀ hm_neat hA_mem hN_pos hA_pow
    have hM_scal : (ψ₀ (D.diagEmb γ)).val = Matrix.scalar (Fin 2) z := by
      have h1 : ψ₀ (D.diagEmb γ) = ψ₀ g * A * (ψ₀ g)⁻¹ := by
        dsimp [A]; simp only [map_mul, map_inv]; group
      have hsz : Matrix.scalar (Fin 2) z = z • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [h1, Units.val_mul, Units.val_mul, hz, hsz, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h_alg : quatMap (algebraMap F (New.LocField v₀)) γ.val =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) z := by
      apply (φ v₀).injective
      have hloc : (D.evalAt v₀ (D.diagEmb γ) : D.atFinPlace v₀) =
          quatMap (algebraMap F (New.LocField v₀)) γ.val :=
        QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v₀)
          (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v₀)
          (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v₀)
          (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v₀)
      rw [← hloc]
      change (ψ₀ (D.diagEmb γ)).val = (φ v₀) (algebraMap (New.LocField v₀) (D.atFinPlace v₀) z)
      rw [hM_scal, (φ v₀).commutes]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    have hγ_eq : γ.val = algebraMap F D.Carrier γ.val.re := by
      have hinj : Function.Injective (algebraMap F (New.LocField v₀)) :=
        (algebraMap F (New.LocField v₀)).injective
      ext
      · rfl
      · exact hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imI h_alg)
      · exact hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ h_alg)
      · exact hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imK h_alg)
    have hre_ne : γ.val.re ≠ 0 := fun h0 ↦ γ.ne_zero (by rw [hγ_eq, h0, map_zero])
    exact ⟨Units.mk0 γ.val.re hre_ne, Units.ext hγ_eq.symm⟩
  refine ⟨m, K', K₀, hm_neat, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le, hK₀_le_K,
    hneat, hK'_away, hK₀_char, hmax_v₀, hmax_K₀, fun g hg ↦ ?_⟩
  obtain ⟨u, hu, h, hh, hg'⟩ := hg
  exact ⟨u, ⟨u, hu, 1, (New.localIntGL (Fin 2) v₀).one_mem, by simp⟩, hu.2, h, hh, hg'⟩

lemma qct_centerUnits_match (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k) (D : QuatAlg F)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (v₀ : New.FinPlace F) (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK'_decomp : ∀ g ∈ K', ∃ u_a ∈ K', D.evalAt v₀ u_a = 1 ∧
      ∃ h ∈ New.localIntGL (Fin 2) v₀,
        g = u_a * D.singleQuatUnit v₀ (Units.map (φ v₀).symm.toMonoidHom h))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (f_D' : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf_D' : f_D' ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀) (hf_D'_ne : f_D' ≠ 0)
    (hR_quot : ∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
      f_D' (g * D.singleQuatUnit v₀ (Units.map (φ v₀).symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
      (ω u : ℂ) • f_D' g)
    (a : Fˣ) (ha : D.centerUnitsHom a ∈ D.centerUnitsIn K') :
    ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
      (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) := by
  let ψ₀ : D.QuatAdelic →* GL (Fin 2) (New.LocField v₀) :=
    (Units.map (φ v₀).toMonoidHom).comp (D.evalAt v₀)
  let ι₀ : GL (Fin 2) (New.LocField v₀) →* D.QuatAdelic :=
    (D.singleQuatUnit v₀).comp (Units.map (φ v₀).symm.toMonoidHom)
  have hψ₀_ι₀ (h : GL (Fin 2) (New.LocField v₀)) : ψ₀ (ι₀ h) = h :=
    Units.ext <| by simp [ψ₀, ι₀, evalAt_singleQuatUnit_self']
  let z_v₀ : (New.LocInt v₀)ˣ →* D.QuatAdelic :=
    (D.singleQuatUnit v₀).comp ((Units.map (φ v₀).symm.toMonoidHom).comp
      ((Matrix.GeneralLinearGroup.scalar (Fin 2)).comp
        (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom)))
  obtain ⟨u_a, hu_a_K', hu_a_v₀, h, hh, hdecomp⟩ := hK'_decomp _ ha.2
  have hev_a : D.evalAt v₀ (D.diagEmb (D.centerUnitsHom a)) =
      Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom
        (Units.map (algebraMap F (New.LocField v₀)).toMonoidHom a) := Units.ext <|
    QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.1 v₀) rfl rfl rfl
  have hψ_a : ψ₀ (D.diagEmb (D.centerUnitsHom a)) = h := by
    rw [hdecomp, map_mul, show ψ₀ u_a = 1 from by simp [ψ₀, hu_a_v₀], one_mul]
    exact hψ₀_ι₀ h
  have h_scal : h = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap F (New.LocField v₀)).toMonoidHom a) := by
    rw [← hψ_a]
    apply Units.ext
    change (φ v₀) (D.evalAt v₀ (D.diagEmb (D.centerUnitsHom a)) : D.atFinPlace v₀) = _
    rw [hev_a]
    change (φ v₀) (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      (algebraMap F (New.LocField v₀) a.1)) = _
    rw [(φ v₀).commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  have ha_int : algebraMap F (New.LocField v₀) a.1 ∈ New.LocInt v₀ := by
    have h00 := hh.isIntMatrix 0 0
    simpa [h_scal, Matrix.scalar_apply] using h00
  have ha_inv_int : (algebraMap F (New.LocField v₀) a.1)⁻¹ ∈ New.LocInt v₀ := by
    have h00 := hh.isIntMatrix_inv 0 0
    simpa [h_scal, ← map_inv, Matrix.scalar_apply] using h00
  let u : (New.LocInt v₀)ˣ :=
    ⟨⟨algebraMap F (New.LocField v₀) a.1, ha_int⟩,
     ⟨(algebraMap F (New.LocField v₀) a.1)⁻¹, ha_inv_int⟩,
     Subtype.ext (mul_inv_cancel₀ ((map_ne_zero _).mpr a.ne_zero)),
     Subtype.ext (inv_mul_cancel₀ ((map_ne_zero _).mpr a.ne_zero))⟩
  refine ⟨u, rfl, ?_⟩
  have hz_u : ι₀ h = z_v₀ u := by
    apply quatAdelic_ext'; intro w
    by_cases hw : w = v₀
    · rw [hw]
      simp only [ι₀, z_v₀, MonoidHom.comp_apply, evalAt_singleQuatUnit_self']
      apply Units.ext
      change (φ v₀).symm (h : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) =
        (φ v₀).symm (Matrix.scalar (Fin 2) (u : New.LocField v₀))
      rw [h_scal]; rfl
    · simp [ι₀, z_v₀, evalAt_singleQuatUnit_ne' hw]
  have hnorm_a_abs : |(Algebra.norm ℚ (a : F) : ℝ)| = 1 := by
    have hnrd1 : finIdeleNorm (D.adelicNrd (D.diagEmb (D.centerUnitsHom a))) = 1 :=
      finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K' hK'_cpt ha.2
    have hadelic : D.adelicNrd (D.diagEmb (D.centerUnitsHom a)) = New.principalIdele (a ^ 2) :=
      Units.ext <| by
        change quatNrd (quatMap (algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1)) =
          algebraMap F (New.𝔸f F) (a.1 ^ 2)
        simp [quatNrd, quatMap, sq]
    rw [hadelic, map_pow] at hnrd1
    have hpf := finIdeleNorm_principal_mul_norm a
    have hfin_a : finIdeleNorm (New.principalIdele a) = 1 := by
      have hpos : 0 < finIdeleNorm (New.principalIdele a) := finIdeleNorm_pos _
      rw [sq, finIdeleNorm_mul, ← sq] at hnrd1
      exact (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).mp hnrd1
    simpa [hfin_a] using hpf
  have hnorm_sign : Algebra.norm ℚ (a : F) = 1 ∨ Algebra.norm ℚ (a : F) = -1 := by
    have h1 : |Algebra.norm ℚ (a : F)| = 1 := by exact_mod_cast hnorm_a_abs
    exact abs_eq zero_le_one |>.mp h1
  have hprod_emb : (∏ τ : InfinitePlace F, (τ.embedding (a : F)) ^ (k - 2)) =
      (Algebra.norm ℚ (a : F) : ℂ) := by
    have hprod : ∏ τ : InfinitePlace F, τ.embedding (a : F) = (Algebra.norm ℚ (a : F) : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (a : F))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ (a : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        (fun w ↦ w.embedding (a : F)) (fun φ ↦ φ (a : F)) fun _ ↦ rfl
    rw [Finset.prod_pow, hprod]
    have hk_sub_odd : Odd (k - 2) := by
      obtain ⟨t, ht⟩ := hk_odd
      refine ⟨t - 1, ?_⟩; omega
    rcases hnorm_sign with hs | hs <;> simp [hs, hk_sub_odd.neg_pow]
  have hcomm_away : u_a * ι₀ h = ι₀ h * u_a := quatAdelic_ext' fun w ↦ by
    simp only [map_mul]
    by_cases hw : w = v₀
    · rw [hw]; simp [hu_a_v₀]
    · simp [ι₀, evalAt_singleQuatUnit_ne' hw]
  have hdiag_a : D.diagEmb (D.centerUnitsHom a) = z_v₀ u * u_a := by
    change D.diagEmb (D.centerUnitsHom a) = u_a * ι₀ h at hdecomp
    rw [hdecomp, ← hz_u, hcomm_away]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, f_D' g₀ ≠ 0 := Function.ne_iff.mp hf_D'_ne
  have h_lhs : f_D' (D.diagEmb (D.centerUnitsHom a) * g₀) =
      (Algebra.norm ℚ (a : F) : ℂ) • f_D' g₀ := by
    rw [hf_D'.2.1 (D.centerUnitsHom a) g₀, weightRep_centerUnitsHom', hprod_emb]
  have h_rhs : f_D' (D.diagEmb (D.centerUnitsHom a) * g₀) = (ω u : ℂ) • f_D' g₀ := by
    have hcomm_a : D.diagEmb (D.centerUnitsHom a) * g₀ = g₀ * D.diagEmb (D.centerUnitsHom a) :=
      Units.ext <| by
        have hval : (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
            algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) := by
          ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
        change (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * (g₀ : D.AdelicRing) =
          (g₀ : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing)
        rw [hval, Algebra.commutes]
    rw [hcomm_a, hdiag_a, ← mul_assoc, hf_D'.2.2 u_a (hK'_away u_a hu_a_K' hu_a_v₀)]
    exact hR_quot u g₀
  exact smul_left_injective ℂ hg₀ (h_rhs.symm.trans h_lhs)

end Lib.HilbertGalois.QCT
