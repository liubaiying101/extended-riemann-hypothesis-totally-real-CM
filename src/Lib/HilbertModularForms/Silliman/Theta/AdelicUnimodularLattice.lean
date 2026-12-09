module

public import Lib.HilbertModularForms.Silliman.Theta.UnimodularLattice
public import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Adelic Lattice `L_{t,f}` and Global-to-Adelic Matching

Defines `MS_adelic S` and `L_adelic t` inside `Fin 8 → 𝔸ᶠ[𝓞 F, F]` via `U_adelic_GL_A`,
and proves `algebraMap_vec_mem_L_adelic_iff`, `Q_E8_mem_of_mem_L_unimodular`, and
`Q_E8_pos_of_mem_L_unimodular`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

section AdelicLattice

variable {F : Type} [Field F] [NumberField F]

/-- Finite-adelic `MS S` lattice: `U_adelic_GL_A⁻¹ *ᵥ x ∈ Ô^4 × (b_S Ô)^4`. -/
def MS_adelic (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Submodule (integralAdeles (𝓞 F) F) (Fin 8 → 𝔸ᶠ[𝓞 F, F]) where
  carrier := { x |
    (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec x) (Fin.castAdd 4 j) ∈
      integralAdeles (𝓞 F) F) ∧
    (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec x) (Fin.natAdd 4 j) ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 F (splitBIdeal S))) }
  add_mem' hx hy := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.1 j) (hy.1 j)
    · rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.2 j) (hy.2 j)
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c x hx := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [show (c • x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_mem c.2 (hx.1 j)
    · rw [show (c • x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.2 j)

/-- Finite-adelic `L_{t,f}` lattice: `U_adelic_GL_A⁻¹ *ᵥ x ∈ (a Ô)^4 × (a b_S Ô)^4`. -/
def L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule (integralAdeles (𝓞 F) F) (Fin 8 → 𝔸ᶠ[𝓞 F, F]) where
  carrier := { x |
    (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec x) (Fin.castAdd 4 j) ∈
      finiteAdelicIdeal (splitA t)) ∧
    (∀ j : Fin 4, ((U_adelic_GL_A (F := F))⁻¹.val.mulVec x) (Fin.natAdd 4 j) ∈
      finiteAdelicIdeal (splitA t * splitB t)) }
  add_mem' hx hy := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.1 j) (hy.1 j)
    · rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.2 j) (hy.2 j)
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c x hx := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [show (c • x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.1 j)
    · rw [show (c • x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.2 j)

private theorem completedIdeal_splitBIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) :
    completedIdeal F (splitBIdeal S).1 = ⨅ v ∈ S, completedIdeal F v.asIdeal := by
  classical
  change completedIdeal F (∏ v ∈ S, v.asIdeal) = _
  refine completedIdeal_prod_eq_iInf F (s := S) (N := fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal)
    fun v _ w _ hvw ↦ ?_
  exact Ideal.isCoprime_iff_sup_eq.mpr
    (v.isMaximal.coprime_of_ne w.isMaximal fun h ↦ hvw (HeightOneSpectrum.ext h))

private theorem sum_apply_adele (s : Finset (Fin 8)) (f : Fin 8 → 𝔸ᶠ[𝓞 F, F])
    (v : HeightOneSpectrum (𝓞 F)) : (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, FiniteAdeleRing.add_apply, ih]

private theorem algebraMap_int_adele_apply {F : Type} [Field F] [NumberField F]
    (r : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F r)) v =
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletion F) := by
  rw [FiniteAdeleRing.algebraMap_apply]
  change algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r) = _
  rw [v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := F) r]
  rfl

private theorem hy_eval_mem_integralAdeles {F : Type} [Field F] [NumberField F]
    {ax : Fin 8 → 𝔸ᶠ[𝓞 F, F]} (hxint : ∀ k, ax k ∈ integralAdeles (𝓞 F) F) (i : Fin 8) :
    ((U_adelic_GL_A (F := F))⁻¹.val.mulVec ax i) ∈ integralAdeles (𝓞 F) F := by
  change (∑ k : Fin 8, ((U_adelic_GL_A (F := F))⁻¹.val i k) * ax k) ∈ integralAdeles (𝓞 F) F
  refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ ?_ (hxint k)
  rw [mem_integralAdeles]; intro w; rw [U_adelic_GL_A_inv_apply]; exact (((localU w)⁻¹).val i k).2

private theorem mem_MS_of_algebraMap_vec_mem {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fin 8 → F)
    (hax : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic S) :
    x ∈ MS S := by
  let ax : Fin 8 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)
  let y : Fin 8 → 𝔸ᶠ[𝓞 F, F] := (U_adelic_GL_A (F := F))⁻¹.val.mulVec ax
  have hb_ne : (splitBIdeal S).1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (splitBIdeal S).2
  have hU_mul : ax = (U_adelic_GL_A (F := F)).val.mulVec y := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, show (U_adelic_GL_A (F := F)).val *
        (U_adelic_GL_A (F := F))⁻¹.val = 1 from (U_adelic_GL_A (F := F)).mul_inv,
      Matrix.one_mulVec]
  have hy_int : ∀ i : Fin 8, y i ∈ integralAdeles (𝓞 F) F := fun i ↦ by
    rcases lt_or_ge i.1 4 with hi | hi
    · exact hax.1 ⟨i.1, hi⟩
    · let j4 : Fin 4 := ⟨i.1 - 4, by omega⟩
      have hj4 : Fin.natAdd 4 j4 = i := Fin.ext (by dsimp [j4, Fin.natAdd]; omega)
      have hyb := hax.2 j4
      rw [hj4] at hyb
      obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (splitBIdeal S))
      have ht_int : (t : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
        (toFractionalIdeal_le_one_iff t).mp (ht ▸ FractionalIdeal.coeIdeal_le_one)
      rw [mem_finiteAdelicIdeal_iff t ht] at hyb
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using Subalgebra.mul_mem _ ht_int hyb
  have hxint : ∀ i : Fin 8, ax i ∈ integralAdeles (𝓞 F) F := fun i ↦ by
    rw [hU_mul]
    change (∑ k : Fin 8, ((U_adelic_GL_A (F := F)).val i k) * y k) ∈ integralAdeles (𝓞 F) F
    refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ ?_ (hy_int k)
    rw [mem_integralAdeles]; intro w; rw [U_adelic_GL_A_apply]; exact ((localU w).val i k).2
  have hxO : ∀ i : Fin 8, ∃ r : 𝓞 F, algebraMap (𝓞 F) F r = x i := fun i ↦
    (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (x i)).mp (hxint i)
  choose x₀ hx₀ using hxO
  refine ⟨x₀, funext hx₀, fun v hv ↦ ?_⟩
  let y₀ : Fin 8 → integralAdeles (𝓞 F) F := fun i ↦ ⟨y i, hy_int i⟩
  have hy4_zero : ∀ j : Fin 4, evalRes v (y₀ (Fin.natAdd 4 j)) = 0 := fun j ↦ by
    have hmem : y₀ (Fin.natAdd 4 j) ∈ completedIdeal F (splitBIdeal S).1 :=
      (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hb_ne (y₀ (Fin.natAdd 4 j))).mp (hax.2 j)
    rw [completedIdeal_splitBIdeal, Ideal.mem_iInf] at hmem
    exact (mem_completedIdeal_iff_evalRes_eq_zero v _).mp (Ideal.mem_iInf.mp (hmem v) hv)
  let w : Fin 8 → (𝓞 F ⧸ v.asIdeal) := fun i ↦ evalRes v (y₀ i)
  have hw_eq : (fun i ↦ Ideal.Quotient.mk v.asIdeal (x₀ i)) =
      (U_res v : Matrix (Fin 8) (Fin 8) (𝓞 F ⧸ v.asIdeal)).mulVec w := by
    ext i
    have hi := congrArg (fun z : 𝔸ᶠ[𝓞 F, F] ↦ z v) (congrFun hU_mul i)
    have hax_v : ax i v =
        ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ i) :
          v.adicCompletionIntegers F) : v.adicCompletion F) := by
      dsimp only [ax]; rw [← hx₀ i]; exact algebraMap_int_adele_apply (x₀ i) v
    have hsum_v : ((U_adelic_GL_A (F := F)).val.mulVec y i) v =
        ((∑ k : Fin 8, (localU v).val i k * ⟨y k v, mem_integralAdeles.mp (y₀ k).2 v⟩ :
          v.adicCompletionIntegers F) : v.adicCompletion F) := by
      simp only [Matrix.mulVec, dotProduct, sum_apply_adele, FiniteAdeleRing.mul_apply,
        U_adelic_GL_A_apply]
      push_cast; rfl
    rw [hax_v, hsum_v] at hi
    have hres := congrArg (resMap v) (Subtype.ext hi)
    rw [resMap_algebraMap, map_sum] at hres
    rw [hres]
    simp only [Matrix.mulVec, dotProduct, U_res, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change resMap v ((localU v).val i k) * w k =
      (Matrix.map (localU v).val (resMap v) i k) * w k
    rw [Matrix.map_apply]
  refine ⟨fun j ↦ w (Fin.castAdd 4 j), ?_⟩
  rw [hw_eq]; congr 1; ext i
  rcases lt_or_ge i.1 4 with hi | hi
  · simp only [hi, ↓reduceDIte]; rfl
  · let j4 : Fin 4 := ⟨i.1 - 4, by omega⟩
    have hj : i = Fin.natAdd 4 j4 := Fin.ext (by dsimp [j4, Fin.natAdd]; omega)
    simp only [not_lt.mpr hi, ↓reduceDIte]; rw [hj]; exact hy4_zero j4

private theorem algebraMap_vec_mem_of_mem_MS {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {x : Fin 8 → F} (hx : x ∈ MS S) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic S := by
  obtain ⟨x₀, rfl, hx₀⟩ := hx
  let ax : Fin 8 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (embedIntVec x₀ i)
  let y : Fin 8 → 𝔸ᶠ[𝓞 F, F] := (U_adelic_GL_A (F := F))⁻¹.val.mulVec ax
  have hb_ne : (splitBIdeal S).1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (splitBIdeal S).2
  have hxint : ∀ i : Fin 8, ax i ∈ integralAdeles (𝓞 F) F := fun i ↦ by
    rw [mem_integralAdeles]; intro v
    dsimp only [ax, embedIntVec]
    rw [algebraMap_int_adele_apply (x₀ i) v]
    exact (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ i)).2
  refine ⟨fun j ↦ hy_eval_mem_integralAdeles hxint (Fin.castAdd 4 j), fun j ↦ ?_⟩
  let yj : integralAdeles (𝓞 F) F :=
    ⟨y (Fin.natAdd 4 j), hy_eval_mem_integralAdeles hxint (Fin.natAdd 4 j)⟩
  change (yj : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F ⟨(splitBIdeal S).1,
    mem_nonZeroDivisors_of_ne_zero hb_ne⟩)
  rw [coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hb_ne, completedIdeal_splitBIdeal,
    Ideal.mem_iInf]
  intro v; rw [Ideal.mem_iInf]; intro hv
  rw [mem_completedIdeal_iff_evalRes_eq_zero]
  obtain ⟨u, hu⟩ := hx₀ v hv
  have hcomp_v : ((⟨(yj : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp yj.2 v⟩ :
      v.adicCompletionIntegers F) : v.adicCompletion F) =
      ((∑ k : Fin 8, ((localU v)⁻¹).val (Fin.natAdd 4 j) k *
        algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k) :
        v.adicCompletionIntegers F) : v.adicCompletion F) := by
    change y (Fin.natAdd 4 j) v = _
    simp only [y, Matrix.mulVec, dotProduct, sum_apply_adele, FiniteAdeleRing.mul_apply,
      U_adelic_GL_A_inv_apply, ax, embedIntVec, algebraMap_int_adele_apply]
    push_cast; rfl
  have hres := congrArg (resMap v) (Subtype.ext hcomp_v)
  change evalRes v yj = _ at hres
  rw [hres, map_sum]
  simp_rw [map_mul]
  have hu_vec : (fun k ↦ resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k))) =
      (U_res v : Matrix (Fin 8) (Fin 8) (𝓞 F ⧸ v.asIdeal)).mulVec
        (fun i ↦ if h : i.val < 4 then u ⟨i.val, h⟩ else 0) := by
    ext k; rw [resMap_algebraMap]; exact congrFun hu k
  have hu_pt : ∀ k, resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k)) =
      ((U_res v).val.mulVec (fun i ↦ if h : i.val < 4 then u ⟨i.val, h⟩ else 0)) k :=
    fun k ↦ congrFun hu_vec k
  have hinvU : (U_res v)⁻¹.val = ((localU v)⁻¹).val.map (resMap v) := by
    have h : (U_res v)⁻¹ = Matrix.GeneralLinearGroup.map (resMap v) (localU v)⁻¹ :=
      (map_inv _ _).symm
    rw [h]; rfl
  have hcalc : ∑ k : Fin 8, resMap v (((localU v)⁻¹).val (Fin.natAdd 4 j) k) *
        resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k)) =
      ((U_res v)⁻¹.val.mulVec ((U_res v).val.mulVec
        (fun i ↦ if h : i.val < 4 then u ⟨i.val, h⟩ else 0))) (Fin.natAdd 4 j) := by
    simp_rw [hu_pt]
    simp only [Matrix.mulVec, dotProduct, hinvU, Matrix.map_apply]
  rw [hcalc, Matrix.mulVec_mulVec, show (U_res v)⁻¹.val * (U_res v).val = 1 from (U_res v).inv_mul,
    Matrix.one_mulVec]
  simp only [Fin.natAdd, show ¬ (4 + j.1 < 4) by omega, ↓reduceDIte]

private theorem algebraMap_vec_mem_MS_adelic_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Fin 8 → F) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic S ↔ x ∈ MS S :=
  ⟨mem_MS_of_algebraMap_vec_mem S x, algebraMap_vec_mem_of_mem_MS S⟩

/-- Global-to-adelic characterization of `L_unimodular t`. -/
theorem algebraMap_vec_mem_L_adelic_iff (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : Fin 8 → F) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ L_adelic t ↔ x ∈ L_unimodular t := by
  let a := splitA t
  let S := splitS t
  let ax : Fin 8 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)
  constructor
  · intro hx
    have h1_mem : (1 : F) ∈ (a : FractionalIdeal (𝓞 F)⁰ F) * (a⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ).val := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; exact FractionalIdeal.one_mem_one _
    rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
      Submodule.mul_eq_span_mul_set] at h1_mem
    suffices H : ∀ s ∈ Submodule.span (𝓞 F)
        { z : F | ∃ c ∈ (a : FractionalIdeal (𝓞 F)⁰ F),
          ∃ d ∈ ((a⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), c * d = z },
        s • x ∈ L_unimodular t by
      simpa only [one_smul] using H 1 h1_mem
    intro s hs
    induction hs using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨c, hc, d, hd, rfl⟩
      have hd_x : d • x ∈ MS S := by
        rw [← algebraMap_vec_mem_MS_adelic_iff S (d • x)]
        have hax_smul : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((d • x) i)) =
            algebraMap F 𝔸ᶠ[𝓞 F, F] d • ax := by
          ext i; simp only [ax, Pi.smul_apply, smul_eq_mul, map_mul]
        have hd_ad : algebraMap F 𝔸ᶠ[𝓞 F, F] d ∈
            finiteAdelicIdeal (a⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
          (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hd
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [hax_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hm := mul_mem_finiteAdelicIdeal hd_ad (hx.1 j)
          rwa [inv_mul_cancel, mem_finiteAdelicIdeal_one] at hm
        · rw [hax_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hm := mul_mem_finiteAdelicIdeal hd_ad (hx.2 j)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at hm
      rw [mul_smul]; exact mem_idealSmulSubmodule_of_mem hc hd_x
    | zero => rw [zero_smul]; exact (L_unimodular t).zero_mem
    | add s₁ s₂ _ _ hs₁ hs₂ => rw [add_smul]; exact Submodule.add_mem _ hs₁ hs₂
    | smul r s _ hs => rw [smul_assoc]; exact Submodule.smul_mem _ r hs
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨c, hc, m, hm, rfl⟩
      have hm_ad := (algebraMap_vec_mem_MS_adelic_iff S m).mpr hm
      have hc_ad : algebraMap F 𝔸ᶠ[𝓞 F, F] c ∈ finiteAdelicIdeal a :=
        (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hc
      have hvec : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((c • m) i)) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] c • (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (m i)) := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : ((U_adelic_GL_A (F := F))⁻¹.val.mulVec
            (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (m i))) (Fin.castAdd 4 j) ∈
            finiteAdelicIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
          mem_finiteAdelicIdeal_one.mpr (hm_ad.1 j)
        simpa only [mul_one] using mul_mem_finiteAdelicIdeal hc_ad h1
      · rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_mem_finiteAdelicIdeal hc_ad (hm_ad.2 j)
    | zero =>
      have hz : (fun i : Fin 8 ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((0 : Fin 8 → F) i)) = 0 :=
        funext fun _ ↦ map_zero _
      rw [hz]; exact (L_adelic t).zero_mem
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      have hadd : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((y₁ + y₂) i)) =
          (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (y₁ i)) +
          (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (y₂ i)) := by
        ext i; simp only [Pi.add_apply, map_add]
      rw [hadd]; exact Submodule.add_mem _ hy₁ hy₂
    | smul r y _ hy =>
      have hsm : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((r • y) i)) =
          algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r •
          (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (y i)) := by
        refine funext fun i ↦ ?_
        rw [Pi.smul_apply, Algebra.smul_def, map_mul, Pi.smul_apply,
          ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] r]
        change _ = ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r :
          integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) * _
        rfl
      rw [hsm]
      exact (L_adelic t).smul_mem (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r) hy

theorem Q_E8_mem_of_mem_L_unimodular (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : Fin 8 → F}
    (hx : x ∈ L_unimodular t) :
    Q_E8 x ∈ (t : FractionalIdeal (𝓞 F)⁰ F) := by
  have hx_ad := (algebraMap_vec_mem_L_adelic_iff t x).mpr hx
  let ax : Fin 8 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)
  let u : Fin 8 → 𝔸ᶠ[𝓞 F, F] := (U_adelic_GL_A (F := F))⁻¹.val.mulVec ax
  have hax_eq : ax = (U_adelic_GL_A (F := F)).val.mulVec u := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, show (U_adelic_GL_A (F := F)).val *
        (U_adelic_GL_A (F := F))⁻¹.val = 1 from (U_adelic_GL_A (F := F)).mul_inv,
      Matrix.one_mulVec]
  have hQ_ad : algebraMap F 𝔸ᶠ[𝓞 F, F] (Q_E8 x) = Q_E8 ax := by
    simp [Q_E8, ax, map_sub, map_sum, map_pow, map_add, map_mul]
  rw [← algebraMap_mem_finiteAdelicIdeal_iff t (Q_E8 x), hQ_ad, hax_eq, U_adelic_GL_A_quad u]
  have ht_eq : splitA t * (splitA t * splitB t) = t := by
    rw [← mul_assoc, ← pow_two, split_eq t]
  rw [← ht_eq]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact mul_mem_finiteAdelicIdeal (hx_ad.1 0) (hx_ad.2 0)
  · exact mul_mem_finiteAdelicIdeal (hx_ad.1 1) (hx_ad.2 1)
  · exact mul_mem_finiteAdelicIdeal (hx_ad.1 2) (hx_ad.2 2)
  · exact mul_mem_finiteAdelicIdeal (hx_ad.1 3) (hx_ad.2 3)

theorem Q_E8_pos_of_mem_L_unimodular [NumberField.IsTotallyReal F]
    {x : Fin 8 → F} (hx_nz : x ≠ 0) :
    NumberField.IsTotallyPositive (Q_E8 x) := by
  rw [NumberField.isTotallyPositive_iff]
  intro w hw
  let φ := NumberField.InfinitePlace.embedding_of_isReal hw
  let xr : Fin 8 → ℝ := fun i ↦ φ (x i)
  have hxr_nz : xr ≠ 0 := fun h0 ↦ hx_nz <| funext fun i ↦
    φ.injective (by simpa [xr] using congrFun h0 i)
  have hQ_eq : φ (Q_E8 x) = Q_E8 xr := by
    simp [Q_E8, xr, map_sub, map_sum, map_pow, map_add, map_mul]
  rw [hQ_eq]
  exact lt_of_le_of_ne (Q_E8_nonneg xr)
    (Ne.symm fun h0 ↦ hxr_nz ((Q_E8_eq_zero_iff xr).mp h0))

end AdelicLattice

end Lib.HilbertModularForms.Silliman.Theta
