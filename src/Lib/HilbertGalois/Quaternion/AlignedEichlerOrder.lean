module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.AdelicSplitting
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.MaximalLocalOrders
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.OrderPatching
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Eichler orders aligned with a finite-adelic splitting `AdelicSplitIso D`

Given `e : AdelicSplitIso D` and level `𝔫`, constructs a
maximal order `𝒪₁` aligned with `e.localSplit` at every finite place and an Eichler order `𝒪` of
level `𝔫` such that `IsExactQuatLevelK1 D 𝒪 𝔫 e.localSplit (D.K1Quat e 𝔫)`, together with
`IsLocalProductAt` and `scalarAdelic` compatibility.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma mem_idealMap_LocInt_iff (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) (c : New.LocInt v) :
    c ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ↔
      Valued.v (c : New.LocField v) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors : ℤ)) := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫
  set e : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors
  have hle_pow : 𝔫.1 ≤ v.asIdeal ^ e := (HeightOneSpectrum.le_count_associates_iff_le_pow v h𝔫 e).mp le_rfl
  have hval_coe (r : 𝓞 F) : Valued.v ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) = v.intValuation r := by
    rw [show ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) = algebraMap F (New.LocField v) (r : F)
      from IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v) r]; exact New.v_algebraMap_eq_intValuation r
  constructor
  · intro hc
    let J : Ideal (New.LocInt v) :=
      { carrier := {y | Valued.v (y : New.LocField v) ≤ WithZero.exp (-(e : ℤ))}
        add_mem' := fun ha hb ↦ by simpa using (Valuation.map_add _ _ _).trans (max_le ha hb)
        zero_mem' := by simp
        smul_mem' := fun a y hy ↦ by simpa only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul, Valuation.map_mul] using
          (mul_le_of_le_one_left' (New.mem_LocInt.mp a.property)).trans hy }
    exact (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      change Valued.v ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) ≤ _
      rw [hval_coe]; exact (v.intValuation_le_pow_iff_mem r e).mpr (hle_pow hr) :
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ≤ J) hc
  · intro hc
    obtain ⟨r, hr𝔫, hr_not⟩ := IsConcreteLE.not_le_iff_exists.mp
      (by rw [← HeightOneSpectrum.le_count_associates_iff_le_pow v h𝔫 (e + 1)]; omega : ¬ 𝔫.1 ≤ v.asIdeal ^ (e + 1))
    have hr1 : v.intValuation r ≤ WithZero.exp (-(e : ℤ)) := (v.intValuation_le_pow_iff_mem r e).mpr (hle_pow hr𝔫)
    have hr2 : ¬ v.intValuation r ≤ WithZero.exp (-((e + 1 : ℕ) : ℤ)) := (v.intValuation_le_pow_iff_mem r (e + 1)).not.mpr hr_not
    have hr0 : v.intValuation r ≠ 0 := fun h0 ↦ hr2 (by rw [h0]; exact bot_le)
    have hr_val : v.intValuation r = WithZero.exp (-(e : ℤ)) := by
      rw [← WithZero.exp_log hr0] at hr1 hr2 ⊢; rw [WithZero.exp_le_exp] at hr1 hr2; congr 1; omega
    let r₀ : New.LocInt v := algebraMap (𝓞 F) (New.LocInt v) r
    have hr₀_val : Valued.v (r₀ : New.LocField v) = WithZero.exp (-(e : ℤ)) := by rw [hval_coe, hr_val]
    have hr₀_ne : (r₀ : New.LocField v) ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (by rw [← hr₀_val, h0, map_zero])
    let u : New.LocInt v := ⟨(c : New.LocField v) / (r₀ : New.LocField v),
      New.mem_LocInt.mpr (by rw [map_div₀, hr₀_val]; exact div_le_one_of_le₀ hc bot_le)⟩
    rw [show c = u * r₀ from Subtype.ext (by simp [u, div_mul_cancel₀ _ hr₀_ne])]
    exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hr𝔫)

private lemma mem_completedIdeal_of_forall_val (𝔫 : (Ideal (𝓞 F))⁰) {x : integralAdeles (𝓞 F) F}
    (hx : ∀ v : New.FinPlace F, Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) ≤
      WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors : ℤ))) :
    x ∈ completedIdeal F 𝔫.1 := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v
  have hord : adicOrd t v = ((Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors : ℤ) := by
    rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal F v h𝔫]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp (-adicOrd t v) := by
    rw [adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t v)]
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul,
    valued_coe_units_inv_apply, htv, ← WithZero.exp_neg, neg_neg, hord]
  exact (mul_le_mul_of_nonneg_left (hx v) zero_le).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])

private lemma localConjOrder_le_localOrder_of_GL (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hGL : ∀ g : GL (Fin 2) (New.LocInt v), φ.symm ((g : Matrix (Fin 2) (Fin 2) (New.LocInt v)).map
        (algebraMap (New.LocInt v) (New.LocField v))) ∈ D.localOrder 𝒪 v) :
    D.localConjOrder v φ 1 ≤ D.localOrder 𝒪 v := by
  let R := New.LocInt v; let K := New.LocField v; let L := D.localOrder 𝒪 v
  let U12 (a : R) : GL (Fin 2) R := ⟨!![1, a; 0, 1], !![1, -a; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let U21 (a : R) : GL (Fin 2) R := ⟨!![1, 0; a, 1], !![1, 0; -a, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h12 (a : R) : φ.symm ((!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K)) ∈ L := by
    rw [show (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) R) = (U12 a).1 - (1 : GL (Fin 2) R).1 from
      by ext i j; fin_cases i <;> fin_cases j <;> simp [U12], Matrix.map_sub _ (map_sub _), map_sub]; exact L.sub_mem (hGL (U12 a)) (hGL 1)
  have h21 (a : R) : φ.symm ((!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K)) ∈ L := by
    rw [show (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) R) = (U21 a).1 - (1 : GL (Fin 2) R).1 from
      by ext i j; fin_cases i <;> fin_cases j <;> simp [U21], Matrix.map_sub _ (map_sub _), map_sub]; exact L.sub_mem (hGL (U21 a)) (hGL 1)
  have h11 (a : R) : φ.symm ((!![a, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K)) ∈ L := by
    rw [show (!![a, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) = !![0, a; 0, 0] * !![0, 0; 1, 0] from
      by ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.map_mul, map_mul]; exact L.mul_mem (h12 a) (h21 1)
  have h22 (a : R) : φ.symm ((!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K)) ∈ L := by
    rw [show (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) R) = !![0, 0; 1, 0] * !![0, a; 0, 0] from
      by ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.map_mul, map_mul]; exact L.mul_mem (h21 1) (h12 a)
  rintro x ⟨M, hM⟩
  have hx : x = φ.symm (M.map (algebraMap R K)) := φ.injective (by rw [φ.apply_symm_apply]; simpa using hM)
  rw [hx, show M = !![M 0 0, 0; 0, 0] + !![0, M 0 1; 0, 0] + !![0, 0; M 1 0, 0] + !![0, 0; 0, M 1 1] from
    by ext i j; fin_cases i <;> fin_cases j <;> simp]; simp only [Matrix.map_add _ (map_add _), map_add]
  exact L.add_mem (L.add_mem (L.add_mem (h11 (M 0 0)) (h12 (M 0 1))) (h21 (M 1 0))) (h22 (M 1 1))

private lemma localOrder_le_localConjOrder_of_ge (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (ψ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hle : D.localConjOrder v ψ 1 ≤ D.localOrder 𝒪 v) :
    D.localOrder 𝒪 v ≤ D.localConjOrder v ψ 1 := by
  classical
  intro z hz; obtain ⟨s₀, hs₀_mem, hs₀_fg⟩ := 𝒪.exists_fg; let A : Matrix (Fin 2) (Fin 2) (New.LocField v) := ψ z
  choose Ny hNy using fun (y : s₀) (i j : Fin 2) ↦ exists_nat_v_le_exp v ((ψ (quatMap (algebraMap F (New.LocField v)) y.1)) i j)
  let N : ℕ := Finset.univ.sup fun y : s₀ ↦ Finset.univ.sup fun i : Fin 2 ↦ Finset.univ.sup fun j : Fin 2 ↦ Ny y i j
  have hB_bound (w : D.atFinPlace v) (hw : w ∈ D.localOrder 𝒪 v) (i j : Fin 2) : Valued.v ((ψ w) i j) ≤ WithZero.exp (N : ℤ) := by
    obtain ⟨cw, rfl⟩ := localOrder_mem_span D 𝒪 v s₀ hs₀_mem hs₀_fg hw
    rw [map_sum]; simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun y _ ↦ ?_; rw [map_mul]
    have hNy_le : Ny y i j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans
      (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ Ny y i j) (Finset.mem_univ i))
      (Finset.le_sup (f := fun y ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ Ny y i j) (Finset.mem_univ y)))
    exact (mul_le_mul' (cw y).property (hNy y i j)).trans (by rw [one_mul, WithZero.exp_le_exp]; exact Int.ofNat_le.mpr hNy_le)
  have hA_int (i₀ j₀ : Fin 2) : A i₀ j₀ ∈ New.LocInt v := by
    rw [New.mem_LocInt]; by_contra! hgt
    let E₁ : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of fun i j ↦ if i = 0 ∧ j = i₀ then 1 else 0
    let E₂ : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of fun i j ↦ if i = j₀ ∧ j = 0 then 1 else 0
    let b := ψ.symm (E₁.map (algebraMap (New.LocInt v) (New.LocField v))) * z * ψ.symm (E₂.map (algebraMap (New.LocInt v) (New.LocField v)))
    have hb_mem : b ∈ D.localOrder 𝒪 v := (D.localOrder 𝒪 v).mul_mem ((D.localOrder 𝒪 v).mul_mem (hle ⟨E₁, by simp⟩) hz) (hle ⟨E₂, by simp⟩)
    have hB_eq : ψ b = Matrix.of ![![A i₀ j₀, 0], ![0, 0]] := by
      rw [show ψ b = E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * A * E₂.map (algebraMap (New.LocInt v) (New.LocField v))
        by dsimp [b, A]; simp]; ext r c; fin_cases r <;> fin_cases c <;> simp [E₁, E₂, Matrix.mul_apply]
    have hmat (m : ℕ) : (Matrix.of ![![A i₀ j₀, 0], ![0, 0]]) ^ (m + 1) = Matrix.of ![![(A i₀ j₀) ^ (m + 1), 0], ![0, 0]] := by
      induction m with | zero => simp | succ m ihm =>
        rw [pow_succ, ihm]; ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (lt_trans (by simp) hgt).ne'
    have hm_pos : 1 ≤ Multiplicative.toAdd m := by
      have hlt : (0 : ℤ) < Multiplicative.toAdd m := by rw [← hm, ← WithZero.exp_zero, WithZero.exp, WithZero.coe_lt_coe] at hgt; exact Multiplicative.toAdd_lt.mpr hgt
      omega
    have hle_N := hB_bound (b ^ (N + 1)) ((D.localOrder 𝒪 v).pow_mem hb_mem _) 0 0
    rw [map_pow, hB_eq, hmat N, show (Matrix.of ![![A i₀ j₀ ^ (N + 1), 0], ![0, 0]]) 0 0 = A i₀ j₀ ^ (N + 1) from rfl,
      map_pow, ← hm, ← WithZero.coe_pow, WithZero.exp, WithZero.coe_le_coe] at hle_N
    have hlog : ((N + 1 : ℕ) : ℤ) * Multiplicative.toAdd m ≤ (N : ℤ) := by simpa [← ofAdd_nsmul, nsmul_eq_mul] using Multiplicative.toAdd_le.mpr hle_N
    push_cast at hlog; nlinarith
  exact ⟨Matrix.of fun i j ↦ ⟨A i j, hA_int i j⟩, by rw [show (Matrix.of fun i j ↦ (⟨A i j, hA_int i j⟩ : New.LocInt v)).map
    (algebraMap (New.LocInt v) (New.LocField v)) = A from Matrix.ext fun _ _ ↦ rfl]; simp [A]⟩

/-- Given a finite-adelic splitting `e : AdelicSplitIso D`, there exists a maximal order `𝒪₁` of
`D` whose local order at every finite place `v` is the exact preimage of `M₂(𝓞_v)` under
`e.localSplit v`. -/
theorem exists_aligned_maximalOrder (D : QuatAlg F) (e : AdelicSplitIso D) :
    ∃ 𝒪₁ : D.QuatOrder, D.IsMaximalOrder 𝒪₁ ∧
      ∀ (v : New.FinPlace F) (x : D.atFinPlace v),
        x ∈ D.localOrder 𝒪₁ v ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
            M.map (algebraMap (New.LocInt v) (New.LocField v)) = e.localSplit v x := by
  classical
  obtain ⟨𝒪₀, hmax₀⟩ := D.exists_maximalOrder
  obtain ⟨_, g_inv, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph
  have hg_eq (y) : g_inv y = e.toMulEquiv.symm y := e.toMulEquiv.injective (by rw [hg₂ y, MulEquiv.apply_symm_apply])
  have hU_open : IsOpen ((integralGL F (Fin 2)) ⁻¹' (g_inv ⁻¹' (D.adelicOrderUnits 𝒪₀ : Set D.QuatAdelic))) :=
    ((D.isOpen_adelicOrderUnits 𝒪₀).preimage hg_cont).preimage (continuous_integralGL F (Fin 2))
  obtain ⟨N, hN_ne, hNU⟩ := (TauCeti.GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk (Fin 2)
    (hasBasis_nhds_zero_completedIdeal F)).mem_iff.mp (hU_open.mem_nhds (by simp [hg_eq]))
  let S : Finset (New.FinPlace F) := (Ideal.finite_factors hN_ne).toFinset
  let N₀ : (Ideal (𝓞 F))⁰ := ⟨N, mem_nonZeroDivisors_of_ne_zero hN_ne⟩
  have hloc_out (v : New.FinPlace F) (hv : v ∉ S) : D.localOrder 𝒪₀ v = D.localConjOrder v (e.localSplit v) 1 := by
    have hle : D.localConjOrder v (e.localSplit v) 1 ≤ D.localOrder 𝒪₀ v := by
      refine localConjOrder_le_localOrder_of_GL D 𝒪₀ v (e.localSplit v) fun g ↦ ?_
      let k : ∀ w : New.FinPlace F, GL (Fin 2) (New.LocInt w) := fun w ↦ if h : w = v then h ▸ g else 1
      obtain ⟨M₀, hM₀⟩ := ofLocalIntegralGL_mem_range_integralGL (K := F) (ι := Fin 2) k
      have hM₀_eval (w : New.FinPlace F) (i j : Fin 2) :
          ((M₀ : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j : 𝔸ᶠ[𝓞 F, F]) w =
            ((k w : Matrix (Fin 2) (Fin 2) (New.LocInt w)) i j : New.LocField w) := by
        have h1 := congrArg (fun A : GL (Fin 2) (New.LocField w) ↦ (A : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j)
          (map_proj_ofLocalIntegralGL (K := F) (ι := Fin 2) k w)
        rw [← hM₀, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply] at h1
        change proj F w ((integralGL F (Fin 2) M₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) = _ at h1; rwa [proj_apply, integralGL_apply] at h1
      have hM₀_ker : M₀ ∈ (Matrix.GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (completedIdeal F N))).ker := by
        rw [MonoidHom.mem_ker]; apply Units.ext; apply Matrix.ext; intro i j
        rw [Matrix.GeneralLinearGroup.map_apply, Units.val_one, show (1 : Matrix (Fin 2) (Fin 2) _) i j =
          Ideal.Quotient.mk (completedIdeal F N) ((1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j) from
          by by_cases hij : i = j <;> simp [hij, Matrix.one_apply], Ideal.Quotient.eq]
        refine mem_completedIdeal_of_forall_val N₀ fun w ↦ ?_
        have hsub : ((M₀ i j - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) w =
            ((k w : Matrix (Fin 2) (Fin 2) (New.LocInt w)) i j : New.LocField w) - ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt w)) i j : New.LocField w) := by
          rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, hM₀_eval w i j]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        rw [hsub]; by_cases hwv : w = v
        · subst hwv
          have hcnt : (Associates.mk w.asIdeal).count (Associates.mk N).factors = 0 := by
            by_contra hne; exact hv ((Ideal.finite_factors hN_ne).mem_toFinset.mpr ((Associates.count_ne_zero_iff_dvd hN_ne w.irreducible).mp hne))
          rw [hcnt, Nat.cast_zero, neg_zero, WithZero.exp_zero]
          exact New.mem_LocInt.mp ((k w : Matrix (Fin 2) (Fin 2) (New.LocInt w)) i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocInt w)) i j).property
        · simp [k, hwv]
      have hcomp : Units.map (e.localSplit v).toMonoidHom (D.evalAt v (e.toMulEquiv.symm (integralGL F (Fin 2) M₀))) =
          Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g := by
        rw [← e.map_evalAt v, MulEquiv.apply_symm_apply]; apply Units.ext; apply Matrix.ext; intro i j
        change (integralGL F (Fin 2) M₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = _; rw [integralGL_apply, hM₀_eval v i j]; simp [k]
      have hval_eq : (e.localSplit v).symm ((g : Matrix (Fin 2) (Fin 2) (New.LocInt v)).map (algebraMap (New.LocInt v) (New.LocField v))) =
          ((D.evalAt v (e.toMulEquiv.symm (integralGL F (Fin 2) M₀)) : (D.atFinPlace v)ˣ) : D.atFinPlace v) := by
        apply (e.localSplit v).injective; rw [(e.localSplit v).apply_symm_apply]
        exact (congrArg (fun A : GL (Fin 2) (New.LocField v) ↦ (A : Matrix (Fin 2) (Fin 2) (New.LocField v))) hcomp).symm
      rw [hval_eq]; exact ((by simpa [hg_eq] using hNU hM₀_ker : e.toMulEquiv.symm (integralGL F (Fin 2) M₀) ∈ D.adelicOrderUnits 𝒪₀) v).1
    exact le_antisymm (localOrder_le_localConjOrder_of_ge D 𝒪₀ v (e.localSplit v) hle) hle
  obtain ⟨𝒪₁, h𝒪₁_in, h𝒪₁_out⟩ := D.exists_patchedOrder 𝒪₀ S (fun v _ ↦ e.localSplit v) (fun _ _ ↦ 1)
  refine ⟨𝒪₁, D.isMaximalOrder_of_localConj hmax₀ S (fun v hv ↦ ⟨e.localSplit v, 1, h𝒪₁_in v hv⟩) h𝒪₁_out, fun v x ↦ ?_⟩
  rw [show D.localOrder 𝒪₁ v = D.localConjOrder v (e.localSplit v) 1 from if hv : v ∈ S then h𝒪₁_in v hv else (h𝒪₁_out v hv).trans (hloc_out v hv)]
  change (∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v), e.localSplit v x =
      (1 : GL (Fin 2) (New.LocField v)).val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * (1 : GL (Fin 2) (New.LocField v)).inv) ↔ _
  simp only [Units.val_one, Units.inv_eq_val_inv, inv_one, one_mul, mul_one, eq_comm]

/-- Given `e : AdelicSplitIso D` and level `𝔫`, there exists an Eichler order `𝒪` of level `𝔫`
for which `D.K1Quat e 𝔫` is the exact `K₁(𝔫)` level subgroup (`IsExactQuatLevelK1`), open and
compact in `D.QuatAdelic`. -/
theorem exists_aligned_eichlerOrder_exactK1 (D : QuatAlg F) (e : AdelicSplitIso D)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ 𝒪 : D.QuatOrder,
      D.IsEichlerOrder 𝔫 𝒪 ∧
      IsExactQuatLevelK1 D 𝒪 𝔫 e.localSplit (D.K1Quat e 𝔫) ∧
      IsOpen ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) ∧
      IsCompact ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
  classical
  have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫
  obtain ⟨𝒪₁, hmax₁, h𝒪₁_loc⟩ := exists_aligned_maximalOrder D e
  have h𝒪₁_conj (v : New.FinPlace F) : D.localOrder 𝒪₁ v = D.localConjOrder v (e.localSplit v) 1 := by
    ext x; rw [h𝒪₁_loc v x]; change _ ↔ ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v), e.localSplit v x =
      (1 : GL (Fin 2) (New.LocField v)).val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * (1 : GL (Fin 2) (New.LocField v)).inv; simp [eq_comm]
  let S : Finset (New.FinPlace F) := (Ideal.finite_factors h𝔫).toFinset
  let exp_v (v : New.FinPlace F) : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors
  let gS (v : New.FinPlace F) (_ : v ∈ S) : GL (Fin 2) (New.LocField v) := TauCeti.diagGL ![1, New.uniformizer v ^ exp_v v]
  obtain ⟨𝒪₂, h𝒪₂_in, h𝒪₂_out⟩ := D.exists_patchedOrder 𝒪₁ S (fun v _ ↦ e.localSplit v) gS
  have hmax₂ : D.IsMaximalOrder 𝒪₂ := D.isMaximalOrder_of_localConj hmax₁ S (fun v hv ↦ ⟨e.localSplit v, gS v hv, h𝒪₂_in v hv⟩) h𝒪₂_out
  obtain ⟨𝒪, h𝒪_car, h𝒪_loc⟩ := D.exists_quatOrderInf 𝒪₁ 𝒪₂
  have hloc_spec (v : New.FinPlace F) (x : D.atFinPlace v) :
      x ∈ D.localOrder 𝒪 v ↔ ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
        M.map (algebraMap (New.LocInt v) (New.LocField v)) = e.localSplit v x ∧ M 1 0 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
    by_cases hv : v ∈ S
    · rw [h𝒪_loc v, Subring.mem_inf, h𝒪₁_conj v, h𝒪₂_in v hv]
      set u : (New.LocField v)ˣ := New.uniformizer v ^ exp_v v
      have hu_val : Valued.v (u : New.LocField v) = WithZero.exp (-(exp_v v : ℤ)) := by simp [u, New.v_uniformizer, ← WithZero.exp_nsmul]
      have hu_int : (u : New.LocField v) ∈ New.LocInt v := by rw [New.mem_LocInt, hu_val, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      constructor
      · rintro ⟨⟨M, hM⟩, ⟨M₂, hM₂⟩⟩; refine ⟨M, by simpa using hM.symm, ?_⟩; rw [mem_idealMap_LocInt_iff]
        have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦ A 1 0) (hM.symm.trans hM₂)
        have h10' : ((M 1 0 : New.LocInt v) : New.LocField v) = (u : New.LocField v) * ((M₂ 1 0 : New.LocInt v) : New.LocField v) := by
          simpa [gS, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, ← map_inv, u] using h10
        rw [h10', Valuation.map_mul, hu_val]; exact mul_le_of_le_one_right bot_le (New.mem_LocInt.mp (M₂ 1 0).property)
      · rintro ⟨M, hM, hM10⟩; refine ⟨⟨M, by simpa using hM.symm⟩, ?_⟩
        have hM10_val := (mem_idealMap_LocInt_iff 𝔫 v (M 1 0)).mp hM10
        let N : Matrix (Fin 2) (Fin 2) (New.LocField v) := (gS v hv)⁻¹.val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * (gS v hv).val
        have hN_int (i j : Fin 2) : N i j ∈ New.LocInt v := by
          rw [show N i j = ((![(1 : (New.LocField v)ˣ), u]⁻¹ i : (New.LocField v)ˣ) : New.LocField v) * ((M i j : New.LocInt v) : New.LocField v) *
            ((![(1 : (New.LocField v)ˣ), u] j : (New.LocField v)ˣ) : New.LocField v) from by simp [N, gS, u, ← map_inv, TauCeti.diagGL_coe]]
          fin_cases i <;> fin_cases j
          · simp [(M 0 0).property]
          · rw [New.mem_LocInt]; simpa [Valuation.map_mul] using mul_le_one' (New.mem_LocInt.mp (M 0 1).property) (New.mem_LocInt.mp hu_int)
          · rw [New.mem_LocInt]; simpa [Valuation.map_mul, hu_val, ← WithZero.exp_neg, neg_neg] using
              (mul_le_mul' le_rfl hM10_val).trans_eq (by rw [← WithZero.exp_add]; simp [exp_v])
          · rw [mul_assoc, mul_left_comm, ← Units.val_mul, Pi.inv_apply, inv_mul_cancel, Units.val_one, mul_one]; exact (M _ _).property
        refine ⟨Matrix.of fun i j ↦ ⟨N i j, hN_int i j⟩, ?_⟩
        rw [show (Matrix.of fun i j ↦ (⟨N i j, hN_int i j⟩ : New.LocInt v)).map (algebraMap (New.LocInt v) (New.LocField v)) = N
          from Matrix.ext fun _ _ ↦ rfl, ← hM]; simp [N, mul_assoc, Units.inv_eq_val_inv]
    · rw [h𝒪_loc v, h𝒪₂_out v hv, inf_idem, h𝒪₁_loc v x]
      have he0 : exp_v v = 0 := by by_contra hne; exact hv ((Ideal.finite_factors h𝔫).mem_toFinset.mpr ((Associates.count_ne_zero_iff_dvd h𝔫 v.irreducible).mp hne))
      constructor
      · rintro ⟨M, hM⟩; refine ⟨M, hM, ?_⟩
        rw [mem_idealMap_LocInt_iff, show (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors = 0 from he0]; simpa using New.mem_LocInt.mp (M 1 0).property
      · rintro ⟨M, hM, _⟩; exact ⟨M, hM⟩
  have hK1_iff (g : D.QuatAdelic) : g ∈ D.K1Quat e 𝔫 ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ v : New.FinPlace F, ∃ M : GL (Fin 2) (New.LocInt v),
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M = Units.map (e.localSplit v).toMonoidHom (D.evalAt v g) ∧
        (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 0 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ∧
        (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 1 - 1 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
    constructor
    · intro hg
      have h_eval (k : D.QuatAdelic) (hk : k ∈ D.K1Quat e 𝔫) (v : New.FinPlace F) :
          ∃ M : GL (Fin 2) (New.LocInt v),
            Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M = Units.map (e.localSplit v).toMonoidHom (D.evalAt v k) ∧
            (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 0 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ∧
            (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 1 - 1 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
        obtain ⟨hγ_int, hγ_inv, hγ10, hγ11⟩ := mem_level1_iff.mp hk; let γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := e.toMulEquiv k
        have hloc_int (i j : Fin 2) : (Matrix.GeneralLinearGroup.map (New.evalAt v) γ : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j ∈ New.LocInt v := by
          simpa using mem_integralAdeles.mp (hγ_int i j) v
        have hloc_inv (i j : Fin 2) : (↑(Matrix.GeneralLinearGroup.map (New.evalAt v) γ)⁻¹ : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j ∈ New.LocInt v := by
          rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]; exact mem_integralAdeles.mp (hγ_inv i j) v
        have hvi := (Matrix.GeneralLinearGroup.map (New.evalAt v) γ).val_inv; have hiv := (Matrix.GeneralLinearGroup.map (New.evalAt v) γ).inv_val
        let M : GL (Fin 2) (New.LocInt v) := ⟨Matrix.of (fun i j ↦ ⟨_, hloc_int i j⟩), Matrix.of (fun i j ↦ ⟨_, hloc_inv i j⟩),
          Matrix.ext (fun i j ↦ Subtype.ext (by have := congrArg (fun A : Matrix _ _ _ ↦ A i j) hvi; by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using this)),
          Matrix.ext (fun i j ↦ Subtype.ext (by have := congrArg (fun A : Matrix _ _ _ ↦ A i j) hiv; by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using this))⟩
        have hM_eq : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M = Units.map (e.localSplit v).toMonoidHom (D.evalAt v k) := by
          rw [← e.map_evalAt v k]; exact Units.ext (Matrix.ext fun i j ↦ rfl)
        have hle_pow : 𝔫.1 ≤ v.asIdeal ^ exp_v v := (HeightOneSpectrum.le_count_associates_iff_le_pow v h𝔫 (exp_v v)).mp le_rfl
        exact ⟨M, hM_eq, (mem_idealMap_LocInt_iff 𝔫 v _).mpr (valued_le_of_mem_completedIdeal hle_pow hγ10),
          (mem_idealMap_LocInt_iff 𝔫 v _).mpr (by simpa [M] using valued_le_of_mem_completedIdeal hle_pow hγ11)⟩
      refine ⟨fun v ↦ ?_, h_eval g hg⟩
      obtain ⟨M₁, hM₁, hM₁10, _⟩ := h_eval g hg v; obtain ⟨M₂, hM₂, hM₂10, _⟩ := h_eval g⁻¹ ((D.K1Quat e 𝔫).inv_mem hg) v
      exact ⟨(hloc_spec v _).mpr ⟨M₁.1, by simpa using congrArg Units.val hM₁, hM₁10⟩, (hloc_spec v _).mpr ⟨M₂.1, by simpa using congrArg Units.val hM₂, hM₂10⟩⟩
    · rintro ⟨_, hM_all⟩; choose M hM_eq hM10 hM11 using hM_all; let γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := e.toMulEquiv g
      have hM_entry (v : New.FinPlace F) (i j : Fin 2) :
          ((M v : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j : New.LocField v) = (γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v :=
        congrArg (fun A : GL (Fin 2) (New.LocField v) ↦ (A : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) ((hM_eq v).trans (e.map_evalAt v g).symm)
      have hM_inv_entry (v : New.FinPlace F) (i j : Fin 2) :
          ((↑(M v)⁻¹ : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j : New.LocField v) = (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := by
        have h1 := congrArg (fun A : GL (Fin 2) (New.LocField v) ↦
            ((A⁻¹ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) ((hM_eq v).trans (e.map_evalAt v g).symm)
        rw [← map_inv, ← map_inv] at h1; simp only [Matrix.GeneralLinearGroup.map_apply, New.evalAt_apply] at h1; exact h1
      refine mem_level1_iff.mpr ⟨
        fun i j ↦ mem_integralAdeles.mpr fun v ↦ hM_entry v i j ▸ (M v i j).property,
        fun i j ↦ mem_integralAdeles.mpr fun v ↦ hM_inv_entry v i j ▸ ((↑(M v)⁻¹ : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j).property,
        mem_completedIdeal_of_forall_val 𝔫 fun v ↦ by
          change Valued.v ((γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ _; rw [← hM_entry v 1 0]; exact (mem_idealMap_LocInt_iff 𝔫 v (M v 1 0)).mp (hM10 v),
        mem_completedIdeal_of_forall_val 𝔫 fun v ↦ by
          change Valued.v ((γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1) ≤ _; rw [← hM_entry v 1 1]; exact (mem_idealMap_LocInt_iff 𝔫 v (M v 1 1 - 1)).mp (hM11 v)⟩
  have hcompact : IsCompact ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
    obtain ⟨_, g_inv, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph
    rw [show ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) = g_inv '' (K1 𝔫 : Set _) from Set.ext fun x ↦
      ⟨fun hx ↦ ⟨e.toMulEquiv x, hx, hg₁ x⟩, fun ⟨y, hy, hx⟩ ↦ by rw [← hx]; change e.toMulEquiv (g_inv y) ∈ K1 𝔫; rwa [hg₂ y]⟩]
    exact (isCompact_level1 F 𝔫.1).image hg_cont
  exact ⟨𝒪, ⟨𝒪₁, 𝒪₂, hmax₁, hmax₂, h𝒪_car, fun v _ ↦ ⟨e.localSplit v, hloc_spec v⟩⟩, ⟨fun _ hg ↦ (hK1_iff _).mp hg |>.1, hloc_spec, hK1_iff⟩,
    (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using h𝔫)).preimage e.isHomeomorph.continuous, hcompact⟩

/-- The pulled-back level subgroup `D.K1Quat e 𝔫` splits off its `v`-factor at every finite place. -/
theorem isLocalProductAt_K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰)
    (v : New.FinPlace F) :
    IsLocalProductAt D (D.K1Quat e 𝔫) v := by
  classical
  intro u hu; have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫; obtain ⟨hu_int, hu_inv, hu10, hu11⟩ := mem_level1_iff.mp hu
  let x := D.singleQuatUnit v (D.evalAt v u); let γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := e.toMulEquiv x
  have h_single (y : D.QuatAdelic) (w : New.FinPlace F) (i j : Fin 2) :
      (e.toMulEquiv (D.singleQuatUnit v (D.evalAt v y)) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j w =
        if h : w = v then h ▸ (e.toMulEquiv y : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v else (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j := by
    have hev_self : D.evalAt v (D.singleQuatUnit v (D.evalAt v y)) = D.evalAt v y := Units.ext <| QuaternionAlgebra.ext
      (by change (1 + New.singleAdele v (((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).re - 1)) v = _; simp)
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imI) v = _; simp)
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imJ) v = _; simp)
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imK) v = _; simp)
    have hev_ne {w' : New.FinPlace F} (hw : w' ≠ v) : D.evalAt w' (D.singleQuatUnit v (D.evalAt v y)) = 1 := Units.ext <| QuaternionAlgebra.ext
      (by change (1 + New.singleAdele v (((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).re - 1)) w' = 1; simp [New.singleAdele_of_ne hw])
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imI) w' = 0; simp [New.singleAdele_of_ne hw])
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imJ) w' = 0; simp [New.singleAdele_of_ne hw])
      (by change (New.singleAdele v ((D.evalAt v y : (D.atFinPlace v)ˣ) : D.atFinPlace v).imK) w' = 0; simp [New.singleAdele_of_ne hw])
    have h1 := congrArg (fun A : GL (Fin 2) (New.LocField w) ↦ (A : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j)
      (e.map_evalAt w (D.singleQuatUnit v (D.evalAt v y)))
    change (e.toMulEquiv (D.singleQuatUnit v (D.evalAt v y)) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j w = _ at h1; rw [h1]; split_ifs with hw
    · subst hw; rw [hev_self, ← e.map_evalAt w y]; rfl
    · rw [hev_ne hw, map_one]; rfl
  have hγ_inv_w (w : New.FinPlace F) (i j : Fin 2) : (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j w =
      if h : w = v then h ▸ (↑(e.toMulEquiv u)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v else (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j := by
    have hx_inv : γ⁻¹ = e.toMulEquiv (D.singleQuatUnit v (D.evalAt v u⁻¹)) := by dsimp only [γ, x]; rw [← map_inv, ← map_inv, ← map_inv]
    rw [hx_inv, (map_inv e.toMulEquiv u).symm]; exact h_single u⁻¹ w i j
  refine mem_level1_iff.mpr ⟨
    fun i j ↦ mem_integralAdeles.mpr fun w ↦ by
      change ((γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) w ∈ _; rw [h_single u w i j]; split_ifs with hw
      · subst hw; exact mem_integralAdeles.mp (hu_int i j) w
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply, one_mem, zero_mem],
    fun i j ↦ mem_integralAdeles.mpr fun w ↦ by
      change ((↑γ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) w ∈ _; rw [hγ_inv_w w i j]; split_ifs with hw
      · subst hw; exact mem_integralAdeles.mp (hu_inv i j) w
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply, one_mem, zero_mem],
    mem_completedIdeal_of_forall_val 𝔫 fun w ↦ by
      change Valued.v ((γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 w) ≤ _; rw [h_single u w 1 0]; split_ifs with hw
      · subst hw; exact valued_le_of_mem_completedIdeal ((HeightOneSpectrum.le_count_associates_iff_le_pow w h𝔫 _).mp le_rfl) hu10
      · simp,
    mem_completedIdeal_of_forall_val 𝔫 fun w ↦ by
      change Valued.v ((γ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 w - 1) ≤ _; rw [h_single u w 1 1]; split_ifs with hw
      · subst hw; simpa using valued_le_of_mem_completedIdeal ((HeightOneSpectrum.le_count_associates_iff_le_pow w h𝔫 _).mp le_rfl) hu11
      · simp⟩

/-- Any finite-adelic splitting `e : AdelicSplitIso D` identifies `D.scalarAdelic x` with
`scalarGL x`. -/
theorem adelicSplitIso_scalarAdelic (D : QuatAlg F) (e : AdelicSplitIso D) (x : (New.𝔸f F)ˣ) :
    e.toMulEquiv (D.scalarAdelic x) = scalarGL x := by
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  have h1 := congrArg (fun A : GL (Fin 2) (New.LocField v) ↦ (A : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j)
    (e.map_evalAt v (D.scalarAdelic x))
  change (e.toMulEquiv (D.scalarAdelic x) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = _ at h1; rw [h1]
  have hsc : (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v) =
      algebraMap (New.LocField v) (D.atFinPlace v) ((x : New.𝔸f F) v) := QuaternionAlgebra.ext rfl rfl rfl rfl
  change (e.localSplit v (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v)) i j = (scalarGL x : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v
  rw [hsc, (e.localSplit v).commutes]
  by_cases hij : i = j <;> simp [hij, scalarGL, Matrix.algebraMap_eq_diagonal]

end Lib.HilbertGalois