module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP40
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP41
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP42
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP43
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP44Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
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

lemma twistedOrbital_split_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    {μ₁ μ₂ : New.LocField w}
    (hγ : γ.1 = Matrix.diagonal ![μ₁, μ₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hlam₁_le : Valued.v lam₁ ≤ 1) (hlam₂_le : Valued.v lam₂ ≤ 1)
    (hdet : Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    {c_diff : ℕ} (hdiff : Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ))) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) = 4 * (v.q : ℂ) ^ c_diff := by
  intro v σ_loc K_w Z_γ
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * (δ.det : New.LocField v) := by
    have htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = lam₁ + lam₂ := by
      rw [hδ]; simp
    have hdt : (δ.det : New.LocField v) = lam₁ * lam₂ := by
      change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdt]
    intro h
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination h)))
  have hZγ_eq := Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ δ hreg hnorm
  have hMγ_eq : maxCompactSubgroup Z_γ = Z_γ ⊓ K_w :=
    twSplit_Mγ_eq hd hd8 hσ w hwσ hram γ δ hne hδ hnorm
  have hμ_norm : μ₁ * σ μ₁ = ι lam₁ ∧ μ₂ * σ μ₂ = ι lam₂ := by
    have h1 := congrArg Units.val hnorm
    rw [Units.val_mul] at h1
    have h00 := congrFun (congrFun h1 0) 0
    have h11 := congrFun (congrFun h1 1) 1
    simp [Matrix.GeneralLinearGroup.map, hδ, hγ, Matrix.mul_apply,
      Fin.sum_univ_two] at h00 h11
    exact ⟨h00.symm, h11.symm⟩
  have hμ₁_v : Valued.v μ₁ ≤ 1 := by
    have hsq : Valued.v μ₁ ^ 2 = Valued.v lam₁ ^ 2 := by
      rw [pow_two]; conv_lhs => rhs; rw [← hσv μ₁]
      rw [← map_mul, hμ_norm.1, v_locMap_ram_eq_sq w hram]
    by_contra! hgt
    have h1 : Valued.v lam₁ ^ 2 ≤ 1 := by rw [pow_two]; exact mul_le_one' hlam₁_le hlam₁_le
    have h2 : (1 : WithZero (Multiplicative ℤ)) < Valued.v μ₁ ^ 2 := by
      rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
    exact not_lt_of_ge (hsq ▸ h1) h2
  have hμ₂_v : Valued.v μ₂ ≤ 1 := by
    have hsq : Valued.v μ₂ ^ 2 = Valued.v lam₂ ^ 2 := by
      rw [pow_two]; conv_lhs => rhs; rw [← hσv μ₂]
      rw [← map_mul, hμ_norm.2, v_locMap_ram_eq_sq w hram]
    by_contra! hgt
    have h1 : Valued.v lam₂ ^ 2 ≤ 1 := by rw [pow_two]; exact mul_le_one' hlam₂_le hlam₂_le
    have h2 : (1 : WithZero (Multiplicative ℤ)) < Valued.v μ₂ ^ 2 := by
      rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
    exact not_lt_of_ge (hsq ▸ h1) h2
  have hdet_w : Valued.v (γ.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    have hdet_prod : (γ.det : New.LocField w) * σ (γ.det : New.LocField w) = ι (δ.det : New.LocField v) := by
      change γ.1.det * σ γ.1.det = ι δ.1.det
      have h1 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1.det) hnorm
      rw [Units.val_mul, Matrix.det_mul] at h1
      have hιd : (ι_loc δ).1.det = ι δ.1.det := by
        change (δ.1.map ι).det = ι δ.1.det
        simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
      have hσd : (σ_loc γ).1.det = σ γ.1.det := by
        change (γ.1.map σ).det = σ γ.1.det
        simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
      rw [hιd, hσd] at h1; exact h1.symm
    have hsq : Valued.v (γ.det : New.LocField w) ^ 2 = WithZero.exp (-2 * (k : ℤ)) := by
      rw [pow_two]; conv_lhs => rhs; rw [← hσv (γ.det : New.LocField w)]
      rw [← map_mul, hdet_prod, v_locMap_ram_eq_sq w hram, hdet, ← WithZero.exp_nsmul]
      congr 1; simp
    have h0 : Valued.v (γ.det : New.LocField w) ≠ 0 := Valued.v.zero_iff.not.mpr γ.det.ne_zero
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
    rw [← hm, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hm, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  obtain ⟨π, hπv, hπσ⟩ := exists_anti_uniformizer hd.pos hd8 hσ w hwσ hram
  have hπσ_fix : σ ((π : New.LocField w) ^ 2) = (π : New.LocField w) ^ 2 := by
    rw [map_pow, hπσ, neg_sq]
  obtain ⟨π₀, hπ₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hπσ_fix
  have hπ₀_v : Valued.v π₀ = WithZero.exp (-1) := by
    have hsq : Valued.v (ι π₀) = WithZero.exp (-2) := by
      rw [hπ₀, map_pow, hπv, ← WithZero.exp_nsmul]; simp
    rw [v_locMap_ram_eq_sq w hram] at hsq
    have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Valuation.map_zero, zero_pow two_ne_zero] at hsq
      exact WithZero.exp_ne_zero hsq.symm
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hπ₀_ne)
    rw [← hm, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hm, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  obtain ⟨⟨p₁, q₁⟩, hμ₁_eq, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ μ₁
  obtain ⟨⟨p₂, q₂⟩, hμ₂_eq, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ μ₂
  have hpq₁ : Valued.v p₁ ≤ 1 ∧ Valued.v q₁ ≤ 1 :=
    (locMap_add_anti_val_le_one w hram hπv p₁ q₁).mp (hμ₁_eq ▸ hμ₁_v)
  have hpq₂ : Valued.v p₂ ≤ 1 ∧ Valued.v q₂ ≤ 1 :=
    (locMap_add_anti_val_le_one w hram hπv p₂ q₂).mp (hμ₂_eq ▸ hμ₂_v)
  have hnorm_pq₁ : p₁ ^ 2 - π₀ * q₁ ^ 2 = lam₁ := by
    apply ι.injective
    have hσμ₁ : σ μ₁ = ι p₁ - ι q₁ * (π : New.LocField w) := by
      rw [hμ₁_eq, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
    rw [map_sub, map_pow, map_mul, map_pow, hπ₀, ← hμ_norm.1, hσμ₁, hμ₁_eq]; ring
  have hnorm_pq₂ : p₂ ^ 2 - π₀ * q₂ ^ 2 = lam₂ := by
    apply ι.injective
    have hσμ₂ : σ μ₂ = ι p₂ - ι q₂ * (π : New.LocField w) := by
      rw [hμ₂_eq, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
    rw [map_sub, map_pow, map_mul, map_pow, hπ₀, ← hμ_norm.2, hσμ₂, hμ₂_eq]; ring
  let L : ℤ → New.LocField w →+ New.LocField w := twSplitL w hwσ μ₁ μ₂
  let W (ε₀ ε₁ : Fin 2) : Type := twSplitW w hwσ μ₁ μ₂ ε₀ ε₁
  have hcardW (ε₀ ε₁ : Fin 2) : Nat.card (W ε₀ ε₁) = v.q ^ c_diff :=
    card_twSplitW hd hd8 hσ w hwσ hram hne hμ₁_v hμ₂_v hdiff hπv hπσ hπ₀ hπ₀_v
      hμ₁_eq hμ₂_eq hpq₁ hpq₂ hnorm_pq₁ hnorm_pq₂ ε₀ ε₁
  have hfinW (ε₀ ε₁ : Fin 2) : Finite (W ε₀ ε₁) :=
    Nat.finite_of_card_ne_zero (by rw [hcardW ε₀ ε₁]; exact pow_ne_zero c_diff (finPlace_q_pos v).ne')
  let M_γ : Subgroup (GL (Fin 2) (New.LocField w)) := Z_γ ⊓ K_w
  let _ (ε₀ ε₁ : Fin 2) : MulAction M_γ (W ε₀ ε₁) :=
    twSplitMulAction hd hd8 hσ w hwσ hram γ δ hne hδ hnorm μ₁ μ₂ ε₀ ε₁
  let _ (ε₀ ε₁ : Fin 2) : Fintype (W ε₀ ε₁) := Fintype.ofFinite (W ε₀ ε₁)
  let _ (ε₀ ε₁ : Fin 2) : Fintype (Quotient (MulAction.orbitRel M_γ (W ε₀ ε₁))) := Fintype.ofFinite _
  let Idx := Σ p : Fin 2 × Fin 2, Quotient (MulAction.orbitRel M_γ (W p.1 p.2))
  let toDCγ : Idx →
      DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
        (K_w : Set (GL (Fin 2) (New.LocField w))) := fun idx ↦
    DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val)
      (Quotient.out (Quotient.out idx.2 : W idx.1.1 idx.1.2)).1)
  have hZ_rep_same {ε₀ ε₀' ε₁ ε₁' : Fin 2}
      {x₁ : (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))}
      {x₂ : (locIntBallSubgroup w (ε₀'.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁'.val))} :
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁.1) =
          DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂.1) ↔
        ∃ h0 : ε₀ = ε₀', ∃ h1 : ε₁ = ε₁',
          (Quotient.mk'' (QuotientAddGroup.mk x₁ : W ε₀ ε₁) :
            Quotient (MulAction.orbitRel M_γ (W ε₀ ε₁))) =
          Quotient.mk'' (QuotientAddGroup.mk ⟨x₂.1, by cases h0; cases h1; exact x₂.2⟩ : W ε₀ ε₁) := by
    rw [twSplit_Z_rep_same_raw hd hd8 hσ w hwσ hram γ δ hne hδ hnorm hπv ε₀ ε₀' ε₁ ε₁' x₁.1 x₂.1]
    constructor
    · rintro ⟨rfl, rfl, m, hm⟩
      refine ⟨rfl, rfl, (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨m, QuotientAddGroup.eq.mpr ?_⟩)).symm⟩
      exact hm
    · rintro ⟨rfl, rfl, h⟩
      obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
      exact ⟨rfl, rfl, m, QuotientAddGroup.eq.mp hm⟩
  have htoDC_inj : Function.Injective toDCγ := fun idx₁ idx₂ h ↦ by
    obtain ⟨h0, h1, horb⟩ := hZ_rep_same.mp h
    rcases idx₁ with ⟨⟨ε₀, ε₁⟩, o₁⟩
    rcases idx₂ with ⟨⟨ε₀', ε₁'⟩, o₂⟩
    dsimp only at h0 h1 horb; subst h0 h1
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hq1 : (QuotientAddGroup.mk o₁.out.out : W ε₀ ε₁) = o₁.out := Quotient.out_eq' o₁.out
    have hq2 : (QuotientAddGroup.mk o₂.out.out : W ε₀ ε₁) = o₂.out := Quotient.out_eq' o₂.out
    rw [hq1, hq2, Quotient.out_eq', Quotient.out_eq'] at horb
    exact horb
  have hstabγ (ε₀ ε₁ : Fin 2)
      (x : (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))) :
      Z_γ ⊓ K_w.map (MulAut.conj (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x.1)).toMonoidHom =
        (MulAction.stabilizer M_γ (QuotientAddGroup.mk x : W ε₀ ε₁)).map M_γ.subtype := by
    ext z
    rw [twSplit_stab_raw hd hd8 hσ w hwσ hram γ δ hne hδ hnorm hπv ε₀ ε₁ x.1 z]
    simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.coe_subtype]
    constructor
    · rintro ⟨m, rfl, hm⟩; exact ⟨m, QuotientAddGroup.eq.mpr hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, rfl, QuotientAddGroup.eq.mp hm⟩
  have hcoverγ (q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _))
      (hq : matBallFn w k (q.out⁻¹ * γ * σ_loc q.out) ≠ 0) :
      q ∈ Set.range toDCγ :=
    twSplit_cover hd hd8 hσ w hwσ hram k γ δ hne hδ hγ hnorm hμ₁_v hμ₂_v hdet_w hZγ_eq
      hπv hπσ q hq
  have hweightγ (idx : Idx) :
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ idx).out).toMonoidHom) =
        (Nat.card (M_γ ⧸ MulAction.stabilizer M_γ idx.2.out) : ℂ) := by
    have hmem : (toDCγ idx).out ∈ DoubleCoset.doubleCoset
        (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1) (Z_γ : Set _) K_w := by
      have hmk : DoubleCoset.mk Z_γ K_w (toDCγ idx).out =
          DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1) := by
        rw [DoubleCoset.out_eq']
      exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hz, k', hk', hq_out⟩
    rw [hq_out, commensIndex_doubleCoset_eq Z_γ K_w hz hk', hMγ_eq]
    have hq_orb : (QuotientAddGroup.mk idx.2.out.out : W idx.1.1 idx.1.2) = idx.2.out :=
      Quotient.out_eq' idx.2.out
    rw [hstabγ idx.1.1 idx.1.2 idx.2.out.out, hq_orb]
    let H := MulAction.stabilizer M_γ idx.2.out
    have hsub_eq : (H.map M_γ.subtype).subgroupOf M_γ = H := by
      ext m; simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    have hfin_MH : Finite (M_γ ⧸ (H.map M_γ.subtype).subgroupOf M_γ) := by
      rw [hsub_eq]
      exact Finite.of_injective
        (Quotient.lift (fun m : M_γ ↦ m • idx.2.out) fun m₁ m₂ h ↦ by
          have h12 : m₁⁻¹ * m₂ ∈ H := QuotientGroup.leftRel_apply.mp h
          rw [MulAction.mem_stabilizer_iff] at h12
          calc m₁ • idx.2.out = m₁ • ((m₁⁻¹ * m₂) • idx.2.out) := by rw [h12]
            _ = m₂ • idx.2.out := by rw [← mul_smul]; simp)
        (Quotient.ind fun m₁ ↦ Quotient.ind fun m₂ h ↦ by
          change m₁ • idx.2.out = m₂ • idx.2.out at h
          exact QuotientGroup.eq.mpr (by
            change m₁⁻¹ * m₂ ∈ H
            rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]))
    have heq_sub : H.map M_γ.subtype ≤ M_γ := by rintro _ ⟨m, _, rfl⟩; exact m.2
    rw [commensIndex_eq_natCard_of_le M_γ (H.map M_γ.subtype) heq_sub, hsub_eq]
  have hvalγ (idx : Idx) :
      matBallFn w k ((toDCγ idx).out⁻¹ * γ * σ_loc (toDCγ idx).out) = 1 := by
    have hmem : (toDCγ idx).out ∈ DoubleCoset.doubleCoset
        (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1) (Z_γ : Set _) K_w := by
      have hmk : DoubleCoset.mk Z_γ K_w (toDCγ idx).out =
          DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1) := by
        rw [DoubleCoset.out_eq']
      exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hz, k', hk', hq_out⟩
    have hzt : z⁻¹ * γ * σ_loc z = γ := by
      have hcm : z * γ * (σ_loc z)⁻¹ = γ := hz
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [hcm]
        _ = γ := by group
    have hσk' : σ_loc k' ∈ K_w := by
      change k' ∈ New.localIntGL (Fin 2) w at hk'
      rw [mem_localIntGL_iff_det w] at hk' ⊢
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (σ (k'.1 i j)) ≤ 1; rw [hσv]; exact hk'.1 i j
      · change Valued.v (σ_loc k').1.det = 1
        have hd' : (σ_loc k').1.det = σ k'.1.det := by
          dsimp only [σ_loc, σ]
          simp [Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
        rw [hd', hσv]; exact hk'.2
    have heq : (toDCγ idx).out⁻¹ * γ * σ_loc (toDCγ idx).out =
        k'⁻¹ * ((glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1)⁻¹ * γ *
          σ_loc (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1)) * σ_loc k' := by
      rw [hq_out, map_mul, map_mul]
      calc (z * glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1 * k')⁻¹ * γ *
            (σ_loc z * σ_loc (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1) * σ_loc k')
          = k'⁻¹ * ((glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1)⁻¹ *
              (z⁻¹ * γ * σ_loc z) *
              σ_loc (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val) idx.2.out.out.1)) * σ_loc k' := by group
        _ = _ := by rw [hzt]
    have hx_mem : Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ idx.1.2.val) idx.2.out.out.1) ≤
        WithZero.exp (-(idx.1.1.val : ℤ)) := idx.2.out.out.2
    rw [heq, matBallFn_biinv w k _ _ _ (K_w.inv_mem hk') hσk',
      twSplit_conj_ball_iff w hwσ k γ hγ hμ₁_v hμ₂_v hdet_w hπv hπσ idx.1.1 idx.1.2 idx.2.out.out.1,
      ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h]
  have hsum_dc :
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) =
      ∑ p : Fin 2 × Fin 2, ∑' orb : Quotient (MulAction.orbitRel M_γ (W p.1 p.2)),
        commensIndex (maxCompactSubgroup Z_γ)
          (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ ⟨p, orb⟩).out).toMonoidHom) *
          matBallFn w k ((toDCγ ⟨p, orb⟩).out⁻¹ * γ * σ_loc (toDCγ ⟨p, orb⟩).out) := by
    rw [tsum_eq_sum (s := Finset.univ.image toDCγ) fun q hq ↦ by
      have hm0 : matBallFn w k (q.out⁻¹ * γ * σ_loc q.out) = 0 := by
        by_contra hne0
        exact hq (Finset.mem_image.mpr (by
          obtain ⟨idx, hidx⟩ := hcoverγ q hne0
          exact ⟨idx, Finset.mem_univ idx, hidx⟩))
      rw [hm0, mul_zero],
      Finset.sum_image (fun a _ b _ h ↦ htoDC_inj h)]
    change (∑ x : Idx,
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ x).out).toMonoidHom) *
        matBallFn w k ((toDCγ x).out⁻¹ * γ * σ_loc (toDCγ x).out)) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have htsum_p :
        (∑' orb : Quotient (MulAction.orbitRel M_γ (W p.1 p.2)),
          commensIndex (maxCompactSubgroup Z_γ)
            (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ ⟨p, orb⟩).out).toMonoidHom) *
            matBallFn w k ((toDCγ ⟨p, orb⟩).out⁻¹ * γ * σ_loc (toDCγ ⟨p, orb⟩).out)) =
        ∑ orb : Quotient (MulAction.orbitRel M_γ (W p.1 p.2)),
          commensIndex (maxCompactSubgroup Z_γ)
            (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ ⟨p, orb⟩).out).toMonoidHom) *
            matBallFn w k ((toDCγ ⟨p, orb⟩).out⁻¹ * γ * σ_loc (toDCγ ⟨p, orb⟩).out) :=
      tsum_fintype _
    rw [← htsum_p]
  rw [hsum_dc]
  have hblock (p : Fin 2 × Fin 2) :
      (∑' orb : Quotient (MulAction.orbitRel M_γ (W p.1 p.2)),
        commensIndex (maxCompactSubgroup Z_γ)
          (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ ⟨p, orb⟩).out).toMonoidHom) *
          matBallFn w k ((toDCγ ⟨p, orb⟩).out⁻¹ * γ * σ_loc (toDCγ ⟨p, orb⟩).out)) =
        (v.q : ℂ) ^ c_diff := by
    have h1 := tsum_orbit_card_eq_card (G := M_γ) (α := W p.1 p.2) (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ rfl)
      (fun orb ↦ commensIndex (maxCompactSubgroup Z_γ)
        (Z_γ ⊓ K_w.map (MulAut.conj (toDCγ ⟨p, orb⟩).out).toMonoidHom) *
        matBallFn w k ((toDCγ ⟨p, orb⟩).out⁻¹ * γ * σ_loc (toDCγ ⟨p, orb⟩).out))
      (fun orb ↦ by rw [hweightγ ⟨p, orb⟩, hvalγ ⟨p, orb⟩])
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card,
      hcardW p.1 p.2, Nat.cast_pow]
  simp_rw [hblock, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
