module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP21
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma maxCompactSubgroup_map_conj_aut {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z : Subgroup G) (P : G) :
    (maxCompactSubgroup Z).map (MulAut.conj P).toMonoidHom =
      maxCompactSubgroup (Z.map (MulAut.conj P).toMonoidHom) := by
  have step {A : Subgroup G} (Q : G) :
      (maxCompactSubgroup A).map (MulAut.conj Q).toMonoidHom ≤
        maxCompactSubgroup (A.map (MulAut.conj Q).toMonoidHom) := by
    rw [Subgroup.map_le_iff_le_comap]
    refine iSup₂_le fun U hUA ↦ iSup_le fun hUc ↦ ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have hU_le : U.map (MulAut.conj Q).toMonoidHom ≤ A.map (MulAut.conj Q).toMonoidHom :=
      Subgroup.map_mono hUA
    have hU_c : IsCompact ((U.map (MulAut.conj Q).toMonoidHom : Subgroup G) : Set G) := by
      change IsCompact ((fun u ↦ Q * u * Q⁻¹) '' (U : Set G))
      exact hUc.image (by fun_prop)
    exact le_iSup_of_le (U.map (MulAut.conj Q).toMonoidHom)
      (le_iSup_of_le hU_le (le_iSup_of_le hU_c le_rfl))
  refine le_antisymm (step P) ?_
  have h2 := Subgroup.map_mono (step (A := Z.map (MulAut.conj P).toMonoidHom) P⁻¹)
    (f := (MulAut.conj P).toMonoidHom)
  have hcancel_sub (S : Subgroup G) :
      (S.map (MulAut.conj P⁻¹).toMonoidHom).map (MulAut.conj P).toMonoidHom = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv, show P * (P⁻¹ * u * P) * P⁻¹ = u by group]
      exact hu
    · intro hx
      refine ⟨P⁻¹ * x * P, ⟨x, hx, ?_⟩, ?_⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  have hcancel_Z : (Z.map (MulAut.conj P).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom = Z := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv, show P⁻¹ * (P * u * P⁻¹) * P = u by group]
      exact hu
    · intro hx
      refine ⟨P * x * P⁻¹, ⟨x, hx, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  rw [hcancel_sub, hcancel_Z] at h2
  exact h2

lemma orbital_conj_eq {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (δ P : GL (Fin 2) (New.LocField u)) (φ : GL (Fin 2) (New.LocField u) → ℂ)
    (hφ : ∀ g k, k ∈ New.localIntGL (Fin 2) u → φ (k⁻¹ * g * k) = φ g) :
    let K_u := New.localIntGL (Fin 2) u
    let Z := Subgroup.centralizer {δ}
    let δ' := P⁻¹ * δ * P
    let Z' := Subgroup.centralizer {δ'}
    (∑' q : DoubleCoset.Quotient (Z : Set _) (K_u : Set _),
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K_u.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ * q.out)) =
    ∑' q' : DoubleCoset.Quotient (Z' : Set _) (K_u : Set _),
      commensIndex (maxCompactSubgroup Z') (Z' ⊓ K_u.map (MulAut.conj q'.out).toMonoidHom) *
      φ (q'.out⁻¹ * δ' * q'.out) := by
  intro K_u Z δ' Z'
  have hZ_eq : Z.map (MulAut.conj P⁻¹).toMonoidHom = Z' := by
    ext z'
    dsimp only [Z, Z']
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      calc δ' * (P⁻¹ * z * P) = P⁻¹ * (δ * z) * P := by dsimp only [δ']; group
        _ = P⁻¹ * (z * δ) * P := by rw [hz]
        _ = (P⁻¹ * z * P) * δ' := by dsimp only [δ']; group
    · intro hz'
      refine ⟨P * z' * P⁻¹, ?_, by group⟩
      calc δ * (P * z' * P⁻¹) = P * (δ' * z') * P⁻¹ := by dsimp only [δ']; group
        _ = P * (z' * δ') * P⁻¹ := by rw [hz']
        _ = (P * z' * P⁻¹) * δ := by dsimp only [δ']; group
  let e : DoubleCoset.Quotient (Z : Set _) (K_u : Set _) ≃
      DoubleCoset.Quotient (Z' : Set _) (K_u : Set _) :=
    { toFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z' K_u (P⁻¹ * g)) fun a b hab ↦ by
        obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        exact DoubleCoset.eq.mpr ⟨P⁻¹ * z * P, hZ_eq ▸ ⟨z, hz, rfl⟩, k, hk, by group⟩
      invFun := Quotient.lift (fun g' ↦ DoubleCoset.mk Z K_u (P * g')) fun a b hab ↦ by
        obtain ⟨z', hz', k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        have hz : P * z' * P⁻¹ ∈ Z := by
          rw [← hZ_eq] at hz'
          obtain ⟨z, hz, he⟩ := hz'
          change P⁻¹ * z * P = z' at he
          rw [← he, show P * (P⁻¹ * z * P) * P⁻¹ = z by group]; exact hz
        exact DoubleCoset.eq.mpr ⟨P * z' * P⁻¹, hz, k, hk, by group⟩
      left_inv := Quotient.ind fun g ↦ by
        change DoubleCoset.mk Z K_u (P * (P⁻¹ * g)) = DoubleCoset.mk Z K_u g; simp
      right_inv := Quotient.ind fun g' ↦ by
        change DoubleCoset.mk Z' K_u (P⁻¹ * (P * g')) = DoubleCoset.mk Z' K_u g'; simp }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun q ↦ ?_
  have heq : e q = DoubleCoset.mk Z' K_u (P⁻¹ * q.out) := by
    conv_lhs => rw [← DoubleCoset.out_eq' q]
    rfl
  have hmem : (e q).out ∈ DoubleCoset.doubleCoset (P⁻¹ * q.out) (Z' : Set _) K_u := by
    have hmk : DoubleCoset.mk Z' K_u (e q).out = DoubleCoset.mk Z' K_u (P⁻¹ * q.out) := by
      rw [DoubleCoset.out_eq', heq]
    exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
  rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z', hz', k, hk, hq_out⟩
  have hz'_conj : z'⁻¹ * δ' * z' = δ' := by
    have hcm : δ' * z' = z' * δ' := hz' δ' rfl
    calc z'⁻¹ * δ' * z' = z'⁻¹ * (δ' * z') := by group
      _ = z'⁻¹ * (z' * δ') := by rw [hcm]
      _ = δ' := by group
  have hval : φ ((e q).out⁻¹ * δ' * (e q).out) = φ (q.out⁻¹ * δ * q.out) := by
    rw [hq_out]
    calc φ ((z' * (P⁻¹ * q.out) * k)⁻¹ * δ' * (z' * (P⁻¹ * q.out) * k))
        = φ (k⁻¹ * ((P⁻¹ * q.out)⁻¹ * (z'⁻¹ * δ' * z') * (P⁻¹ * q.out)) * k) := by
            congr 1; group
      _ = φ ((P⁻¹ * q.out)⁻¹ * δ' * (P⁻¹ * q.out)) := by
            rw [hz'_conj]; exact hφ _ _ hk
      _ = φ (q.out⁻¹ * δ * q.out) := by
            congr 1; dsimp only [δ']; group
  have hci : commensIndex (maxCompactSubgroup Z') (Z' ⊓ K_u.map (MulAut.conj (e q).out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K_u.map (MulAut.conj q.out).toMonoidHom) := by
    rw [hq_out, commensIndex_doubleCoset_eq Z' K_u hz' hk]
    have hM_eq : (maxCompactSubgroup Z).map (MulAut.conj P⁻¹).toMonoidHom = maxCompactSubgroup Z' := by
      rw [maxCompactSubgroup_map_conj_aut, hZ_eq]
    have hH_eq : (Z ⊓ K_u.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom =
        Z' ⊓ K_u.map (MulAut.conj (P⁻¹ * q.out)).toMonoidHom := by
      ext g
      have hK_eq : (K_u.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom =
          K_u.map (MulAut.conj (P⁻¹ * q.out)).toMonoidHom := by
        ext x
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨q.out * a * q.out⁻¹, ⟨a, ha, rfl⟩, by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
      constructor
      · rintro ⟨a, ⟨haZ, haK⟩, rfl⟩
        exact ⟨hZ_eq ▸ ⟨a, haZ, rfl⟩, hK_eq ▸ ⟨_, haK, rfl⟩⟩
      · rintro ⟨hgZ', hgK'⟩
        rw [← hZ_eq] at hgZ'; rw [← hK_eq] at hgK'
        rcases hgZ' with ⟨a, haZ, ha⟩
        rcases hgK' with ⟨b, hbK, hb⟩
        exact ⟨a, ⟨haZ, ((MulAut.conj P⁻¹).injective (ha.trans hb.symm)) ▸ hbK⟩, ha⟩
    rw [← hM_eq, ← hH_eq, commensIndex_map_aut]
  rw [hval, hci]

lemma twistedOrbital_conj_eq {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (P : GL (Fin 2) (New.LocField (w.below F)))
    (φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ g k₁ k₂, k₁ ∈ New.localIntGL (Fin 2) w → k₂ ∈ New.localIntGL (Fin 2) w →
      φ (k₁ * g * k₂) = φ g) :
    let ι_loc := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl :
      New.LocField (w.below F) →+* New.LocField w)
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let P_w := ι_loc P
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ
    let γ' := P_w⁻¹ * γ * P_w
    let Z_γ' := twistedCentralizer w hwσ γ'
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ * σ_loc q.out)) =
    ∑' q' : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q'.out).toMonoidHom) *
      φ (q'.out⁻¹ * γ' * σ_loc q'.out) := by
  intro ι_loc σ_loc P_w K_w Z_γ γ' Z_γ'
  have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
  have hZ_eq : Z_γ.map (MulAut.conj P_w⁻¹).toMonoidHom = Z_γ' := by
    ext z'
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z * γ * (σ_loc z)⁻¹ = γ := hz
      change (P_w⁻¹ * z * P_w) * γ' * (σ_loc (P_w⁻¹ * z * P_w))⁻¹ = γ'
      rw [map_mul, map_mul, map_inv, hσP]
      calc (P_w⁻¹ * z * P_w) * (P_w⁻¹ * γ * P_w) * (P_w⁻¹ * σ_loc z * P_w)⁻¹
          = P_w⁻¹ * (z * γ * (σ_loc z)⁻¹) * P_w := by group
        _ = P_w⁻¹ * γ * P_w := by rw [hz']
    · intro hz'
      refine ⟨P_w * z' * P_w⁻¹, ?_, by group⟩
      have hz'' : z' * γ' * (σ_loc z')⁻¹ = γ' := hz'
      change (P_w * z' * P_w⁻¹) * γ * (σ_loc (P_w * z' * P_w⁻¹))⁻¹ = γ
      rw [map_mul, map_mul, map_inv, hσP]
      calc (P_w * z' * P_w⁻¹) * γ * (P_w * σ_loc z' * P_w⁻¹)⁻¹
          = P_w * (z' * (P_w⁻¹ * γ * P_w) * (σ_loc z')⁻¹) * P_w⁻¹ := by group
        _ = P_w * (P_w⁻¹ * γ * P_w) * P_w⁻¹ := by rw [hz'']
        _ = γ := by group
  let e : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ≃
      DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _) :=
    { toFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z_γ' K_w (P_w⁻¹ * g)) fun a b hab ↦ by
        obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        exact DoubleCoset.eq.mpr ⟨P_w⁻¹ * z * P_w, hZ_eq ▸ ⟨z, hz, rfl⟩, k, hk, by group⟩
      invFun := Quotient.lift (fun g' ↦ DoubleCoset.mk Z_γ K_w (P_w * g')) fun a b hab ↦ by
        obtain ⟨z', hz', k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        have hz : P_w * z' * P_w⁻¹ ∈ Z_γ := by
          rw [← hZ_eq] at hz'
          obtain ⟨z, hz, he⟩ := hz'
          change P_w⁻¹ * z * P_w = z' at he
          rw [← he, show P_w * (P_w⁻¹ * z * P_w) * P_w⁻¹ = z by group]; exact hz
        exact DoubleCoset.eq.mpr ⟨P_w * z' * P_w⁻¹, hz, k, hk, by group⟩
      left_inv := Quotient.ind fun g ↦ by
        change DoubleCoset.mk Z_γ K_w (P_w * (P_w⁻¹ * g)) = DoubleCoset.mk Z_γ K_w g; simp
      right_inv := Quotient.ind fun g' ↦ by
        change DoubleCoset.mk Z_γ' K_w (P_w⁻¹ * (P_w * g')) = DoubleCoset.mk Z_γ' K_w g'; simp }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun q ↦ ?_
  have heq : e q = DoubleCoset.mk Z_γ' K_w (P_w⁻¹ * q.out) := by
    conv_lhs => rw [← DoubleCoset.out_eq' q]
    rfl
  have hmem : (e q).out ∈ DoubleCoset.doubleCoset (P_w⁻¹ * q.out) (Z_γ' : Set _) K_w := by
    have hmk : DoubleCoset.mk Z_γ' K_w (e q).out = DoubleCoset.mk Z_γ' K_w (P_w⁻¹ * q.out) := by
      rw [DoubleCoset.out_eq', heq]
    exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
  rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z', hz', k, hk, hq_out⟩
  have hz'_tw : z'⁻¹ * γ' * σ_loc z' = γ' := by
    have hcz : z' * γ' * (σ_loc z')⁻¹ = γ' := hz'
    calc z'⁻¹ * γ' * σ_loc z' = z'⁻¹ * (z' * γ' * (σ_loc z')⁻¹) * σ_loc z' := by
          conv_lhs => rw [← hcz]
      _ = γ' := by group
  have hval : φ ((e q).out⁻¹ * γ' * σ_loc (e q).out) = φ (q.out⁻¹ * γ * σ_loc q.out) := by
    rw [hq_out, map_mul, map_mul, map_mul, map_inv, hσP]
    calc φ ((z' * (P_w⁻¹ * q.out) * k)⁻¹ * γ' * (σ_loc z' * (P_w⁻¹ * σ_loc q.out) * σ_loc k))
        = φ (k⁻¹ * ((P_w⁻¹ * q.out)⁻¹ * (z'⁻¹ * γ' * σ_loc z') * (P_w⁻¹ * σ_loc q.out)) * σ_loc k) := by
            congr 1; group
      _ = φ ((P_w⁻¹ * q.out)⁻¹ * γ' * (P_w⁻¹ * σ_loc q.out)) := by
            rw [hz'_tw]
            have hσk : σ_loc k ∈ K_w := by
              change σ_loc k ∈ New.localIntGL (Fin 2) w
              change k ∈ New.localIntGL (Fin 2) w at hk
              rw [mem_localIntGL_iff_det w] at hk ⊢
              have hσv : ∀ x : New.LocField w,
                  Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = Valued.v x :=
                New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
              refine ⟨fun i j ↦ ?_, ?_⟩
              · change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ (k.1 i j)) ≤ 1
                rw [hσv]; exact hk.1 i j
              · change Valued.v (σ_loc k).1.det = 1
                have hdet : (σ_loc k).1.det = New.locMap (quadExtGalAut F d).toRingHom hwσ k.1.det := by
                  simp [σ_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
                rw [hdet, hσv]; exact hk.2
            exact hφ _ _ _ (K_w.inv_mem hk) hσk
      _ = φ (q.out⁻¹ * γ * σ_loc q.out) := by
            congr 1; dsimp only [γ']; group
  have hci : commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj (e q).out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) := by
    rw [hq_out, commensIndex_doubleCoset_eq Z_γ' K_w hz' hk]
    have hM_eq : (maxCompactSubgroup Z_γ).map (MulAut.conj P_w⁻¹).toMonoidHom = maxCompactSubgroup Z_γ' := by
      rw [maxCompactSubgroup_map_conj_aut, hZ_eq]
    have hH_eq : (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P_w⁻¹).toMonoidHom =
        Z_γ' ⊓ K_w.map (MulAut.conj (P_w⁻¹ * q.out)).toMonoidHom := by
      ext g
      have hK_eq : (K_w.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P_w⁻¹).toMonoidHom =
          K_w.map (MulAut.conj (P_w⁻¹ * q.out)).toMonoidHom := by
        ext x
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨q.out * a * q.out⁻¹, ⟨a, ha, rfl⟩, by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
      constructor
      · rintro ⟨a, ⟨haZ, haK⟩, rfl⟩
        exact ⟨hZ_eq ▸ ⟨a, haZ, rfl⟩, hK_eq ▸ ⟨_, haK, rfl⟩⟩
      · rintro ⟨hgZ', hgK'⟩
        rw [← hZ_eq] at hgZ'; rw [← hK_eq] at hgK'
        rcases hgZ' with ⟨a, haZ, ha⟩
        rcases hgK' with ⟨b, hbK, hb⟩
        exact ⟨a, ⟨haZ, ((MulAut.conj P_w⁻¹).injective (ha.trans hb.symm)) ▸ hbK⟩, ha⟩
    rw [← hM_eq, ← hH_eq, commensIndex_map_aut]
  rw [hval, hci]

lemma iwahoriPsi_conj_I {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (k : ℕ)
    (g u : GL (Fin 2) (New.LocField (w.below F)))
    (hu : u ∈ localIwahori (w.below F)) :
    iwahoriPsi F d w hwσ k (u⁻¹ * g * u) = iwahoriPsi F d w hwσ k g := by
  let I_v := localIwahori (w.below F)
  obtain ⟨hbi, -⟩ := iwahoriPsi_biEquiv_support hd hd8 hσ w hwσ hram k
  have h1 := (hbi u⁻¹ (g * u) (I_v.inv_mem hu)).1
  have h2 := (hbi u g hu).2
  have hinv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
    localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
  have hne : u.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp
    (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
  have hsq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
    localQuadCharVal_sq w hwσ hne
  rw [mul_assoc u⁻¹ g u, h1, h2, hinv]
  linear_combination (iwahoriPsi F d w hwσ k g) * hsq

lemma orbit_rel_quotient_eq {G : Type*} [Group G] (Z K I : Subgroup G)
    (q : DoubleCoset.Quotient (Z : Set G) (K : Set G))
    (orb : Quotient (MulAction.orbitRel
      ((Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype) (K ⧸ I.subgroupOf K)))
    (x : K ⧸ I.subgroupOf K) (hx : Quotient.mk'' x = orb) :
    ∃ z ∈ Z, ∃ u ∈ I, q.out * x.out.1 = z * (q.out * orb.out.out.1) * u := by
  have hrel : (Quotient.mk'' x : Quotient (MulAction.orbitRel
      ((Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype) (K ⧸ I.subgroupOf K))) =
      Quotient.mk'' orb.out := hx.trans (Quotient.out_eq' orb).symm
  obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hrel)
  have hku : (s.1.1 * orb.out.out.1)⁻¹ * x.out.1 ∈ I := by
    have heq : (QuotientGroup.mk (s.1 * orb.out.out) : K ⧸ I.subgroupOf K) =
        QuotientGroup.mk x.out :=
      (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
          s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
        (hs.trans (Quotient.out_eq' x).symm)
    exact (QuotientGroup.eq.mp heq : (s.1 * orb.out.out)⁻¹ * x.out ∈ I.subgroupOf K)
  refine ⟨q.out * s.1.1 * q.out⁻¹, s.2, (s.1.1 * orb.out.out.1)⁻¹ * x.out.1, hku, by group⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
