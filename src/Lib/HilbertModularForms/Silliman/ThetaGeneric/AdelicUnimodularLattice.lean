module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.UnimodularLattice
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Tactic.TypeStar

/-!
# Adelic Lattice `L_{t,f}` and Global-to-Adelic Matching for `ThetaLatticeData`

Dimension-generic (`n = m + m`) adelic unimodular lattices:
* `MS_adelic D S`, `L_adelic D t` inside `Fin (m + m) → 𝔸ᶠ[𝓞 F, F]` via `D.U_adelic_GL_A`;
* `algebraMap_vec_mem_L_adelic_iff`, `Q_mem_finiteAdelicIdeal_of_mem_L_adelic`,
  `Q_mem_of_mem_L_unimodular`, `Q_pos_of_mem_L_unimodular`;
* `σ_mem_MS_adelic`, `σ_mem_L_adelic` (from `D.U_adelic_GL_A_inv_σ_castAdd` / `natAdd`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (resMap resMap_algebraMap evalRes
  evalRes_algebraMap mem_completedIdeal_iff_evalRes_eq_zero splitA splitS splitBIdeal splitB
  split_eq)

section AdelicLattice

variable {F : Type} [Field F] [NumberField F] {m p : ℕ} (D : ThetaLatticeData m p F)

/-- Finite-adelic `MS D S` lattice: `D.U_adelic_GL_A⁻¹ *ᵥ x ∈ Ô^m × (b_S Ô)^m`. -/
def MS_adelic (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Submodule (integralAdeles (𝓞 F) F) (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) where
  carrier := { x |
    (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec x) (Fin.castAdd m j) ∈ integralAdeles (𝓞 F) F) ∧
    (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec x) (Fin.natAdd m j) ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 F (splitBIdeal S))) }
  add_mem' hx hy := ⟨fun j ↦ by rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.1 j) (hy.1 j),
    fun j ↦ by rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.2 j) (hy.2 j)⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c x hx :=
    ⟨fun j ↦ by
      rw [show (c • x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_mem c.2 (hx.1 j),
     fun j ↦ by
      rw [show (c • x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.2 j)⟩

/-- Finite-adelic `L_{t,f}` lattice: `D.U_adelic_GL_A⁻¹ *ᵥ x ∈ (a Ô)^m × (a b_S Ô)^m`. -/
def L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule (integralAdeles (𝓞 F) F) (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) where
  carrier := { x |
    (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec x) (Fin.castAdd m j) ∈
      finiteAdelicIdeal (splitA t)) ∧
    (∀ j : Fin m, (D.U_adelic_GL_A⁻¹.val.mulVec x) (Fin.natAdd m j) ∈
      finiteAdelicIdeal (splitA t * splitB t)) }
  add_mem' hx hy := ⟨fun j ↦ by rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.1 j) (hy.1 j),
    fun j ↦ by rw [Matrix.mulVec_add, Pi.add_apply]; exact add_mem (hx.2 j) (hy.2 j)⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c x hx :=
    ⟨fun j ↦ by
      rw [show (c • x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.1 j),
     fun j ↦ by
      rw [show (c • x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = (c : 𝔸ᶠ[𝓞 F, F]) • x from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (finiteAdelicIdeal _).smul_mem c (hx.2 j)⟩

/-- `D.σ` preserves `MS_adelic D S`. -/
theorem σ_mem_MS_adelic (S : Finset (HeightOneSpectrum (𝓞 F)))
    {x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]} (hx : x ∈ MS_adelic D S) :
    (D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec x ∈ MS_adelic D S := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [D.U_adelic_GL_A_inv_σ_castAdd]
    exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ (D.σ_adelic _ _).2 (hx.1 j)
  · rw [D.U_adelic_GL_A_inv_σ_natAdd]
    exact (finiteAdelicIdeal _).sum_mem fun j _ ↦
      (finiteAdelicIdeal _).smul_mem (D.σ_adelic _ _) (hx.2 j)

/-- `D.σ` preserves `L_adelic D t`. -/
theorem σ_mem_L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]} (hx : x ∈ L_adelic D t) :
    (D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec x ∈ L_adelic D t := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [D.U_adelic_GL_A_inv_σ_castAdd]
    exact (finiteAdelicIdeal _).sum_mem fun j _ ↦
      (finiteAdelicIdeal _).smul_mem (D.σ_adelic _ _) (hx.1 j)
  · rw [D.U_adelic_GL_A_inv_σ_natAdd]
    exact (finiteAdelicIdeal _).sum_mem fun j _ ↦
      (finiteAdelicIdeal _).smul_mem (D.σ_adelic _ _) (hx.2 j)

private theorem completedIdeal_splitBIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) :
    completedIdeal F (splitBIdeal S).1 = ⨅ v ∈ S, completedIdeal F v.asIdeal := by
  classical
  change completedIdeal F (∏ v ∈ S, v.asIdeal) = _
  refine completedIdeal_prod_eq_iInf F (s := S) (N := fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal)
    fun v _ w _ hvw ↦ Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal fun h ↦ hvw (HeightOneSpectrum.ext h))

private theorem sum_apply_adele {ι : Type*} (s : Finset ι) (f : ι → 𝔸ᶠ[𝓞 F, F])
    (v : HeightOneSpectrum (𝓞 F)) : (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, FiniteAdeleRing.add_apply, ih]

private theorem algebraMap_int_adele_apply (r : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F r)) v =
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletion F) := by
  rw [FiniteAdeleRing.algebraMap_apply]
  change algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r) = _
  rw [v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := F) r]
  rfl

private theorem hy_eval_mem_integralAdeles {ax : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]}
    (hxint : ∀ k, ax k ∈ integralAdeles (𝓞 F) F) (i : Fin (m + m)) :
    (D.U_adelic_GL_A⁻¹.val.mulVec ax i) ∈ integralAdeles (𝓞 F) F := by
  change (∑ k : Fin (m + m), (D.U_adelic_GL_A⁻¹.val i k) * ax k) ∈ integralAdeles (𝓞 F) F
  refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ ?_ (hxint k)
  rw [mem_integralAdeles]; intro w; rw [D.U_adelic_GL_A_inv_apply]; exact (((D.U_local w)⁻¹).val i k).2

private theorem mem_MS_of_algebraMap_vec_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Fin (m + m) → F)
    (hax : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic D S) :
    x ∈ MS D S := by
  let ax : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)
  let y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := D.U_adelic_GL_A⁻¹.val.mulVec ax
  have hb_ne : (splitBIdeal S).1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (splitBIdeal S).2
  have hU_mul : ax = D.U_adelic_GL_A.val.mulVec y := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv, Matrix.one_mulVec]
  have hy_int : ∀ i : Fin (m + m), y i ∈ integralAdeles (𝓞 F) F :=
    Fin.addCases (fun j ↦ hax.1 j) fun j ↦ by
      obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (splitBIdeal S))
      have ht_int : (t : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
        (toFractionalIdeal_le_one_iff t).mp (ht ▸ FractionalIdeal.coeIdeal_le_one)
      have hyb := hax.2 j
      rw [mem_finiteAdelicIdeal_iff t ht] at hyb
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using Subalgebra.mul_mem _ ht_int hyb
  have hxint : ∀ i : Fin (m + m), ax i ∈ integralAdeles (𝓞 F) F := fun i ↦ by
    rw [hU_mul]
    change (∑ k : Fin (m + m), (D.U_adelic_GL_A.val i k) * y k) ∈ integralAdeles (𝓞 F) F
    refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ ?_ (hy_int k)
    rw [mem_integralAdeles]; intro w; rw [D.U_adelic_GL_A_apply]; exact ((D.U_local w).val i k).2
  have hxO : ∀ i : Fin (m + m), ∃ r : 𝓞 F, algebraMap (𝓞 F) F r = x i := fun i ↦
    (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (x i)).mp (hxint i)
  choose x₀ hx₀ using hxO
  refine ⟨x₀, funext hx₀, fun v hv ↦ ?_⟩
  let y₀ : Fin (m + m) → integralAdeles (𝓞 F) F := fun i ↦ ⟨y i, hy_int i⟩
  have hym_zero : ∀ j : Fin m, evalRes v (y₀ (Fin.natAdd m j)) = 0 := fun j ↦ by
    have hmem : y₀ (Fin.natAdd m j) ∈ completedIdeal F (splitBIdeal S).1 :=
      (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hb_ne (y₀ (Fin.natAdd m j))).mp (hax.2 j)
    rw [completedIdeal_splitBIdeal, Ideal.mem_iInf] at hmem
    exact (mem_completedIdeal_iff_evalRes_eq_zero v _).mp (Ideal.mem_iInf.mp (hmem v) hv)
  let w : Fin (m + m) → (𝓞 F ⧸ v.asIdeal) := fun i ↦ evalRes v (y₀ i)
  have hw_eq : (fun i ↦ Ideal.Quotient.mk v.asIdeal (x₀ i)) =
      (D.U_res v : Matrix (Fin (m + m)) (Fin (m + m)) (𝓞 F ⧸ v.asIdeal)).mulVec w := by
    ext i
    have hi := congrArg (fun z : 𝔸ᶠ[𝓞 F, F] ↦ z v) (congrFun hU_mul i)
    have hax_v : ax i v =
        ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ i) :
          v.adicCompletionIntegers F) : v.adicCompletion F) := by
      dsimp only [ax]; rw [← hx₀ i]; exact algebraMap_int_adele_apply (x₀ i) v
    have hsum_v : (D.U_adelic_GL_A.val.mulVec y i) v =
        ((∑ k : Fin (m + m), (D.U_local v).val i k *
            ⟨y k v, mem_integralAdeles.mp (y₀ k).2 v⟩ :
          v.adicCompletionIntegers F) : v.adicCompletion F) := by
      simp only [Matrix.mulVec, dotProduct, sum_apply_adele, FiniteAdeleRing.mul_apply,
        D.U_adelic_GL_A_apply]
      push_cast; rfl
    rw [hax_v, hsum_v] at hi
    have hres := congrArg (resMap v) (Subtype.ext hi)
    rw [resMap_algebraMap, map_sum] at hres
    rw [hres]
    simp only [Matrix.mulVec, dotProduct, ThetaLatticeData.U_res, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change resMap v ((D.U_local v).val i k) * w k =
      (Matrix.map (D.U_local v).val (resMap v) i k) * w k
    rw [Matrix.map_apply]
  refine ⟨fun j ↦ w (Fin.castAdd m j), ?_⟩
  rw [hw_eq]; congr 1
  exact funext <| Fin.addCases (fun j ↦ by rw [Fin.append_left])
    (fun j ↦ by rw [Fin.append_right]; exact hym_zero j)

private theorem algebraMap_vec_mem_of_mem_MS (S : Finset (HeightOneSpectrum (𝓞 F)))
    {x : Fin (m + m) → F} (hx : x ∈ MS D S) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic D S := by
  obtain ⟨x₀, rfl, hx₀⟩ := hx
  let ax : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (embedIntVec x₀ i)
  let y : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := D.U_adelic_GL_A⁻¹.val.mulVec ax
  have hb_ne : (splitBIdeal S).1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (splitBIdeal S).2
  have hxint : ∀ i : Fin (m + m), ax i ∈ integralAdeles (𝓞 F) F := fun i ↦ by
    rw [mem_integralAdeles]; intro v
    dsimp only [ax, embedIntVec]
    rw [algebraMap_int_adele_apply (x₀ i) v]
    exact (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ i)).2
  refine ⟨fun j ↦ hy_eval_mem_integralAdeles D hxint (Fin.castAdd m j), fun j ↦ ?_⟩
  let yj : integralAdeles (𝓞 F) F :=
    ⟨y (Fin.natAdd m j), hy_eval_mem_integralAdeles D hxint (Fin.natAdd m j)⟩
  change (yj : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F ⟨(splitBIdeal S).1,
    mem_nonZeroDivisors_of_ne_zero hb_ne⟩)
  rw [coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hb_ne, completedIdeal_splitBIdeal,
    Ideal.mem_iInf]
  intro v; rw [Ideal.mem_iInf]; intro hv
  rw [mem_completedIdeal_iff_evalRes_eq_zero]
  obtain ⟨u, hu⟩ := hx₀ v hv
  have hcomp_v : ((⟨(yj : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp yj.2 v⟩ :
      v.adicCompletionIntegers F) : v.adicCompletion F) =
      ((∑ k : Fin (m + m), ((D.U_local v)⁻¹).val (Fin.natAdd m j) k *
        algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k) :
        v.adicCompletionIntegers F) : v.adicCompletion F) := by
    change y (Fin.natAdd m j) v = _
    simp only [y, Matrix.mulVec, dotProduct, sum_apply_adele, FiniteAdeleRing.mul_apply,
      D.U_adelic_GL_A_inv_apply, ax, embedIntVec, algebraMap_int_adele_apply]
    push_cast; rfl
  have hres := congrArg (resMap v) (Subtype.ext hcomp_v)
  change evalRes v yj = _ at hres
  rw [hres, map_sum]
  simp_rw [map_mul]
  have hu_pt : ∀ k, resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k)) =
      ((D.U_res v).val.mulVec (Fin.append u 0)) k := fun k ↦ by
    rw [resMap_algebraMap]; exact congrFun hu k
  have hinvU : (D.U_res v)⁻¹.val = ((D.U_local v)⁻¹).val.map (resMap v) := by
    have h : (D.U_res v)⁻¹ = Matrix.GeneralLinearGroup.map (resMap v) (D.U_local v)⁻¹ :=
      (map_inv _ _).symm
    rw [h]; rfl
  have hcalc : ∑ k : Fin (m + m), resMap v (((D.U_local v)⁻¹).val (Fin.natAdd m j) k) *
        resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (x₀ k)) =
      ((D.U_res v)⁻¹.val.mulVec ((D.U_res v).val.mulVec (Fin.append u 0))) (Fin.natAdd m j) := by
    simp_rw [hu_pt]
    simp only [Matrix.mulVec, dotProduct, hinvU, Matrix.map_apply]
  rw [hcalc, Matrix.mulVec_mulVec, (D.U_res v).inv_mul, Matrix.one_mulVec, Fin.append_right]
  rfl

theorem algebraMap_vec_mem_MS_adelic_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Fin (m + m) → F) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ MS_adelic D S ↔ x ∈ MS D S :=
  ⟨mem_MS_of_algebraMap_vec_mem D S x, algebraMap_vec_mem_of_mem_MS D S⟩

/-- Global-to-adelic characterization of `L_unimodular D t`. -/
theorem algebraMap_vec_mem_L_adelic_iff (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : Fin (m + m) → F) :
    (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)) ∈ L_adelic D t ↔ x ∈ L_unimodular D t := by
  let a := splitA t
  let S := splitS t
  let ax : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)
  constructor
  · intro hx
    have h1_mem : (1 : F) ∈ (a : FractionalIdeal (𝓞 F)⁰ F) *
        (a⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ).val := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; exact FractionalIdeal.one_mem_one _
    rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
      Submodule.mul_eq_span_mul_set] at h1_mem
    suffices H : ∀ s ∈ Submodule.span (𝓞 F)
        { z : F | ∃ c ∈ (a : FractionalIdeal (𝓞 F)⁰ F),
          ∃ d ∈ ((a⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), c * d = z },
        s • x ∈ L_unimodular D t by
      simpa only [one_smul] using H 1 h1_mem
    intro s hs
    induction hs using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨c, hc, d, hd, rfl⟩
      have hd_x : d • x ∈ MS D S := by
        rw [← algebraMap_vec_mem_MS_adelic_iff D S (d • x)]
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
    | zero => rw [zero_smul]; exact (L_unimodular D t).zero_mem
    | add s₁ s₂ _ _ hs₁ hs₂ => rw [add_smul]; exact Submodule.add_mem _ hs₁ hs₂
    | smul r s _ hs => rw [smul_assoc]; exact Submodule.smul_mem _ r hs
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨c, hc, y, hy, rfl⟩
      have hy_ad := (algebraMap_vec_mem_MS_adelic_iff D S y).mpr hy
      have hc_ad : algebraMap F 𝔸ᶠ[𝓞 F, F] c ∈ finiteAdelicIdeal a :=
        (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hc
      have hvec : (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((c • y) i)) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] c • (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (y i)) := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : (D.U_adelic_GL_A⁻¹.val.mulVec
            (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (y i))) (Fin.castAdd m j) ∈
            finiteAdelicIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
          mem_finiteAdelicIdeal_one.mpr (hy_ad.1 j)
        simpa only [mul_one] using mul_mem_finiteAdelicIdeal hc_ad h1
      · rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_mem_finiteAdelicIdeal hc_ad (hy_ad.2 j)
    | zero =>
      have hz : (fun i : Fin (m + m) ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] ((0 : Fin (m + m) → F) i)) = 0 :=
        funext fun _ ↦ map_zero _
      rw [hz]; exact (L_adelic D t).zero_mem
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
        rfl
      rw [hsm]
      exact (L_adelic D t).smul_mem (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r) hy

theorem Q_mem_finiteAdelicIdeal_of_mem_L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {z : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]} (hz : z ∈ L_adelic D t) :
    Q_mat D.G z ∈ finiteAdelicIdeal t := by
  let u : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := D.U_adelic_GL_A⁻¹.val.mulVec z
  have hzu : z = D.U_adelic_GL_A.val.mulVec u := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv, Matrix.one_mulVec]
  rw [hzu, D.U_adelic_GL_A_quad u]
  have ht_eq : splitA t * (splitA t * splitB t) = t := by
    rw [← mul_assoc, ← pow_two, split_eq t]
  rw [← ht_eq]
  exact (finiteAdelicIdeal _).sum_mem fun j _ ↦ mul_mem_finiteAdelicIdeal (hz.1 j) (hz.2 j)

theorem Q_mem_of_mem_L_unimodular (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : Fin (m + m) → F}
    (hx : x ∈ L_unimodular D t) :
    Q_mat D.G x ∈ (t : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [← algebraMap_mem_finiteAdelicIdeal_iff t (Q_mat D.G x), map_Q_mat]
  exact Q_mem_finiteAdelicIdeal_of_mem_L_adelic D t ((algebraMap_vec_mem_L_adelic_iff D t x).mpr hx)

theorem Q_pos_of_mem_L_unimodular [NumberField.IsTotallyReal F]
    {x : Fin (m + m) → F} (hx_nz : x ≠ 0) :
    NumberField.IsTotallyPositive (Q_mat D.G x) := by
  rw [NumberField.isTotallyPositive_iff]
  intro w hw
  let φ := NumberField.InfinitePlace.embedding_of_isReal hw
  let xr : Fin (m + m) → ℝ := fun i ↦ φ (x i)
  have hxr_nz : xr ≠ 0 := fun h0 ↦ hx_nz <| funext fun i ↦
    φ.injective (by simpa [xr] using congrFun h0 i)
  rw [map_Q_mat]
  exact D.Q_pos hxr_nz

end AdelicLattice

end Lib.HilbertModularForms.Silliman.ThetaGeneric
