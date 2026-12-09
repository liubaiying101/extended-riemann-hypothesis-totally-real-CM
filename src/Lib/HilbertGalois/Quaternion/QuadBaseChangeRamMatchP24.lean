module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP10
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP23
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP24Aux1
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RecurrenceAndShift
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma ramified_reduction_to_ball {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (hfin : ∀ (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F))),
      ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ.det : New.LocField (w.below F))) →
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
        γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) →
      let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let K_v := New.localIntGL (Fin 2) (w.below F)
      let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
        { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
            calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
              _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
              _ = γ := ha
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
            calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
              _ = γ := by group }
      let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
      (∀ S : Set (GL (Fin 2) (New.LocField w)), IsCompact S →
        {q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) | q.out⁻¹ * γ * σ_loc q.out ∈ S}.Finite) ∧
      (∀ S : Set (GL (Fin 2) (New.LocField (w.below F))), IsCompact S →
        {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) | q.out⁻¹ * δ * q.out ∈ S}.Finite))
    (hbase : ∀ (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F))),
      ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ.det : New.LocField (w.below F))) →
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
        γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) →
      let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let K_v := New.localIntGL (Fin 2) (w.below F)
      let I_v := localIwahori (w.below F)
      let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
        { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
            calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
              _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
              _ = γ := ha
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
            calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
              _ = γ := by group }
      let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) =
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        matBallFn (w.below F) k (q.out⁻¹ * δ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)))
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localKAvg (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out) := by
  let v := w.below F
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  let K_w := New.localIntGL (Fin 2) w
  let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v
  let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
    { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
        calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
          _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
          _ = γ := ha
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
        calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
          _ = γ := by group }
  let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
  obtain ⟨hfin_γ, hfin_δ⟩ := hfin γ δ hreg hnorm
  dsimp only
  rw [orbital_localKAvg_ramBase hd.pos hd8 hσ w hwσ hram γ δ hnorm hfin_δ n]
  have hfin_I_of : ∀ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S →
      {p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _) | p.out⁻¹ * δ * p.out ∈ S}.Finite :=
    finite_iwahori_doubleCoset_of_intGL v δ hfin_δ
  let c_I := localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)
  have hSw_j (j : ℕ) : ∃ S', IsCompact S' ∧
      ∀ g, ((shiftOp w 1)^[j] (matBallFn w (n - 2 * j))) g ≠ 0 → g ∈ S' := by
    obtain ⟨S₀, hS0c, hS0s⟩ := matBallFn_compact_support w (n - 2 * j)
    exact shiftOp_iter_compact_support w 1 j _ hS0c hS0s
  have hSv_j (j : ℕ) : ∃ S', IsCompact S' ∧
      ∀ g, ((shiftOp v 1)^[j] (matBallFn v (n - 2 * j))) g ≠ 0 → g ∈ S' := by
    obtain ⟨S₀, hS0c, hS0s⟩ := matBallFn_compact_support v (n - 2 * j)
    exact shiftOp_iter_compact_support v 1 j _ hS0c hS0s
  have hSI_j (j : ℕ) : ∃ S', IsCompact S' ∧
      ∀ g, ((shiftOp v c_I)^[j] (iwahoriPsi F d w hwσ (n - 2 * j))) g ≠ 0 → g ∈ S' := by
    obtain ⟨-, S₀, hS0c, hS0s⟩ := iwahoriPsi_biEquiv_support hd.pos hd8 hσ w hwσ hram (n - 2 * j)
    exact shiftOp_iter_compact_support v c_I j _ hS0c hS0s
  choose Sw_j hSw_jc hSw_js using hSw_j
  choose Sv_j hSv_jc hSv_js using hSv_j
  choose SI_j hSI_jc hSI_js using hSI_j
  let Sw_all := ⋃ j ∈ Finset.range (n / 2 + 1), Sw_j j
  let Sv_all := ⋃ j ∈ Finset.range (n / 2 + 1), Sv_j j
  let SI_all := ⋃ j ∈ Finset.range (n / 2 + 1), SI_j j
  let fw := (hfin_γ Sw_all (Finset.finite_toSet _ |>.isCompact_biUnion fun j _ ↦ hSw_jc j)).toFinset
  let fv := (hfin_δ Sv_all (Finset.finite_toSet _ |>.isCompact_biUnion fun j _ ↦ hSv_jc j)).toFinset
  let fI := (hfin_I_of SI_all (Finset.finite_toSet _ |>.isCompact_biUnion fun j _ ↦ hSI_jc j)).toFinset
  have hzw (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1))
      (q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _)) (hq : q ∉ fw) :
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp w 1)^[j] (matBallFn w (n - 2 * j))) (q.out⁻¹ * γ * σ_loc q.out) = 0 := by
    have h0 : ((shiftOp w 1)^[j] (matBallFn w (n - 2 * j))) (q.out⁻¹ * γ * σ_loc q.out) = 0 := by
      by_contra hne
      exact hq ((Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hj (hSw_js j _ hne)))
    simp [h0]
  have hzv (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1))
      (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) (hq : q ∉ fv) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp v 1)^[j] (matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out) = 0 := by
    have h0 : ((shiftOp v 1)^[j] (matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out) = 0 := by
      by_contra hne
      exact hq ((Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hj (hSv_js j _ hne)))
    simp [h0]
  have hzI (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1))
      (p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _)) (hp : p ∉ fI) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        ((shiftOp v c_I)^[j] (iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out) = 0 := by
    have h0 : ((shiftOp v c_I)^[j] (iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out) = 0 := by
      by_contra hne
      exact hp ((Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hj (hSI_js j _ hne)))
    simp [h0]
  have hzw_all (q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _)) (hq : q ∉ fw) :
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out) = 0 := by
    rw [localConvPow_eq_recC w n, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mul_left_comm, hzw j hj q hq, mul_zero]
  have hzv_all (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) (hq : q ∉ fv) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) = 0 := by
    rw [localConvPow_eq_recC v n, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mul_left_comm, hzv j hj q hq, mul_zero]
  have hzI_all (p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _)) (hp : p ∉ fI) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) = 0 := by
    rw [localIwahoriTPow_eq_recC hd.pos hd8 hσ w hwσ hram n, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mul_left_comm, hzI j hj p hp, mul_zero]
  have hLHS :
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out)) =
      ∑ j ∈ Finset.range (n / 2 + 1), recC (v.q : ℂ) n j *
        (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
          commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
          ((shiftOp w 1)^[j] (matBallFn w (n - 2 * j))) (q.out⁻¹ * γ * σ_loc q.out)) := by
    rw [tsum_eq_sum (s := fw) hzw_all]
    have hq_exp : ∀ q ∈ fw,
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
          localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
            (recC (v.q : ℂ) n j * ((shiftOp w 1)^[j] (matBallFn w (n - 2 * j)))
              (q.out⁻¹ * γ * σ_loc q.out)) := fun q _ ↦ by
      rw [localConvPow_eq_recC w n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [q_eq_below_of_ram h2 w hram]
    rw [Finset.sum_congr rfl hq_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [tsum_eq_sum (s := fw) (hzw j hj), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hRHS1 :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out)) =
      ∑ j ∈ Finset.range (n / 2 + 1), recC (v.q : ℂ) n j *
        (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((shiftOp v 1)^[j] (matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out)) := by
    rw [tsum_eq_sum (s := fv) hzv_all]
    have hq_exp : ∀ q ∈ fv,
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            (recC (v.q : ℂ) n j * ((shiftOp v 1)^[j] (matBallFn v (n - 2 * j)))
              (q.out⁻¹ * δ * q.out)) := fun q _ ↦ by
      rw [localConvPow_eq_recC v n, Finset.mul_sum]
    rw [Finset.sum_congr rfl hq_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [tsum_eq_sum (s := fv) (hzv j hj), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hRHS2 :
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)) =
      ∑ j ∈ Finset.range (n / 2 + 1), recC (v.q : ℂ) n j *
        (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          ((shiftOp v c_I)^[j] (iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out)) := by
    rw [tsum_eq_sum (s := fI) hzI_all]
    have hp_exp : ∀ p ∈ fI,
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
            (recC (v.q : ℂ) n j * ((shiftOp v c_I)^[j] (iwahoriPsi F d w hwσ (n - 2 * j)))
              (p.out⁻¹ * δ * p.out)) := fun p _ ↦ by
      rw [localIwahoriTPow_eq_recC hd.pos hd8 hσ w hwσ hram n, Finset.mul_sum]
    rw [Finset.sum_congr rfl hp_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [tsum_eq_sum (s := fI) (hzI j hj), Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hLHS, hRHS1, hRHS2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep := shiftOp_iter_step_orbital hd.pos hd8 hσ w hwσ hram (n - 2 * j) (hbase (n - 2 * j))
    j γ δ hreg hnorm
  dsimp only at hstep
  rw [hstep]
  ring

end RecurrenceAndShift

section CentralizerAndFiniteness

open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
