module

public import Lib.General.Algebra.Determinantal.EagonNorthcottComplex
public import Lib.General.Algebra.Determinantal.ExteriorContract
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The Bar-Expanded Buchsbaum–Rim Complex `R(det(φ))`

Constructs the bar-expanded Buchsbaum–Rim complex `R(det(φ))` (`BS2_selfcontained_lead.md` §7.5,
L745–753; Buchsbaum–Rim 1964 §1 p. 200) for any `R`-linear map `φ : F →ₗ[R] V` with
`⋀³ V = 0` and `⋀³ V* = 0`:
* `barWordMod R V n s : ModuleCat.{u} R`: `R ⊗ ⋀^{s₀+1} V* ⊗ ⋯ ⊗ ⋀^{s_{n-1}+1} V*`.
* `barBRDiffGen`, `barBRDiffGen_comp`: generic bar-expanded differential and `d ∘ d = 0` for any
  graded left `⋀^{\le 2} V*`-module `M : ℕ → ModuleCat.{u} R` (reused by `BuchsbaumRimDistinct`).
* `barBRComplex φ`: degree `0` is `⋀² V`, degree `n + 1` is
  `∀ s : Fin n → Fin 2, barWordMod R V n s ⊗[R] ⋀^{2 + barWeight s} F`.
-/

@[expose] public section
open CategoryTheory
open scoped TensorProduct
namespace Lib.General.Algebra.Determinantal
universe u
section BarWords
/-- Shifted exterior weight `2 + ∑ i, (s i + 1)` of `s : Fin n → Fin 2`, splitting definitionally at `Fin.last`. -/
def barWeight2 : ∀ {n : ℕ}, (Fin n → Fin 2) → ℕ
  | 0, _ => 2
  | _ + 1, s => barWeight2 (Fin.init s) + ((s (Fin.last _)).val + 1)
/-- Recursive tensor product `R ⊗ ⋀^{s₀+1} V* ⊗ ⋯ ⊗ ⋀^{s_{n-1}+1} V*`. -/
noncomputable def barWordMod (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] : ∀ (n : ℕ), (Fin n → Fin 2) → ModuleCat.{u} R
  | 0, _ => ModuleCat.of R R
  | n + 1, s => ModuleCat.of R (barWordMod R V n (Fin.init s) ⊗[R] ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V))
/-- Transport along an equality of exterior degrees `a = b`. -/
noncomputable def extCast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {a b : ℕ} (h : a = b) : ⋀[R]^a M →ₗ[R] ⋀[R]^b M := (LinearEquiv.ofEq _ _ (by rw [h])).toLinearMap
/-- Component `(s, t)` of the bar differential `d_bar` on `barWordMod`, merging one adjacent pair of degree-1 factors `(0, 0) ↦ 1` via `wedge11` with alternating sign `(-1)^a`. -/
noncomputable def barWordDiffComp (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] : ∀ (n : ℕ) (s : Fin (n + 2) → Fin 2) (t : Fin (n + 1) → Fin 2), barWordMod R V (n + 2) s →ₗ[R] barWordMod R V (n + 1) t
  | 0, s, t =>
      if h : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1 then
        let m : barWordMod R V 2 s →ₗ[R] barWordMod R V 1 t := (TensorProduct.map LinearMap.id (extCast (by simp [h.2.2]))).comp <| (TensorProduct.map LinearMap.id (TensorProduct.lift (wedge11 (Module.Dual R V)))).comp <| (TensorProduct.assoc R R _ _).toLinearMap.comp <| TensorProduct.map (TensorProduct.map LinearMap.id (extCast (by simp [Fin.init_def, h.1]))) (extCast (by simp [h.2.1]))
        (-1 : R) • m
      else 0
  | n + 1, s, t =>
      let prefixTerm : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 2) t := if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then TensorProduct.map (barWordDiffComp R V n (Fin.init s) (Fin.init t)) (extCast (by rw [hlast])) else 0
      let tailTerm : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 2) t := if htail : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then
          let eBase : barWordMod R V (n + 1) (Fin.init (Fin.init s)) →ₗ[R] barWordMod R V (n + 1) (Fin.init t) := htail.1 ▸ LinearMap.id
          let m : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 2) t := (TensorProduct.map eBase (extCast (by simp [htail.2.2.2]))).comp <| (TensorProduct.map LinearMap.id (TensorProduct.lift (wedge11 (Module.Dual R V)))).comp <| (TensorProduct.assoc R _ _ _).toLinearMap.comp <| TensorProduct.map (TensorProduct.map LinearMap.id (extCast (by simp [Fin.init_def, htail.2.1]))) (extCast (by simp [htail.2.2.1]))
          ((-1 : R) ^ (n + 2)) • m
        else 0
      prefixTerm + tailTerm
private noncomputable def barWordPre (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 2) t := if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then TensorProduct.map (barWordDiffComp R V n (Fin.init s) (Fin.init t)) (extCast (by rw [hlast])) else 0
private noncomputable def barWordTail (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 2) t := if htail : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then ((-1 : R) ^ (n + 2)) • ((TensorProduct.map (htail.1 ▸ LinearMap.id) (extCast (by simp [htail.2.2.2]))).comp <| (TensorProduct.map LinearMap.id (TensorProduct.lift (wedge11 (Module.Dual R V)))).comp <| (TensorProduct.assoc R _ _ _).toLinearMap.comp <| TensorProduct.map (TensorProduct.map LinearMap.id (extCast (by simp [Fin.init_def, htail.2.1]))) (extCast (by simp [htail.2.2.1]))) else 0
private lemma barWordMod_eq_zero {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {s : Fin (n + 1) → Fin 2} {P : Type u} [AddCommGroup P] [Module R P] (f : barWordMod R V (n + 1) s →ₗ[R] P) (h : ∀ (x : barWordMod R V n (Fin.init s)) (γ : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)), f (x ⊗ₜ[R] γ) = 0) : f = 0 := by let f' : (barWordMod R V n (Fin.init s) ⊗[R] ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) →ₗ[R] P := f; have hf : f' = 0 := TensorProduct.ext' fun x γ => (h x γ).trans (LinearMap.zero_apply _).symm; exact LinearMap.ext (LinearMap.congr_fun hf)
private lemma barWordMod_succ_eq_zero {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {s : Fin (n + 2) → Fin 2} {P : Type u} [AddCommGroup P] [Module R P] (f : barWordMod R V (n + 2) s →ₗ[R] P) (h : ∀ (y : barWordMod R V n (Fin.init (Fin.init s))) (α : ⋀[R]^(((Fin.init s) (Fin.last n)).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last (n + 1))).val + 1) (Module.Dual R V)), f ((y ⊗ₜ[R] α) ⊗ₜ[R] β) = 0) : f = 0 := barWordMod_eq_zero f fun x β => LinearMap.congr_fun (barWordMod_eq_zero (f.comp ((TensorProduct.mk R _ _).flip β)) fun y α => h y α β) x
private lemma barWordPre_apply_tmul {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) (x : barWordMod R V (n + 2) (Fin.init s)) (γ : ⋀[R]^((s (Fin.last (n + 2))).val + 1) (Module.Dual R V)) : barWordPre R V n s t (x ⊗ₜ[R] γ) = if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then barWordDiffComp R V n (Fin.init s) (Fin.init t) x ⊗ₜ[R] extCast (by rw [hlast]) γ else 0 := by
  dsimp only [barWordPre]; by_cases hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1))
  · erw [dite_eq_left hlast, TensorProduct.map_tmul]; rw [dite_eq_left hlast]
  · erw [dite_eq_right hlast, LinearMap.zero_apply]; rw [dite_eq_right hlast]; rfl
private lemma barWordTail_apply_tmul {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) (y : barWordMod R V (n + 1) (Fin.init (Fin.init s))) (α : ⋀[R]^(((Fin.init s) (Fin.last (n + 1))).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last (n + 2))).val + 1) (Module.Dual R V)) : barWordTail R V n s t ((y ⊗ₜ[R] α) ⊗ₜ[R] β) = if htail : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then ((-1 : R) ^ (n + 2)) • (((htail.1 ▸ (LinearMap.id : barWordMod R V (n + 1) (Fin.init (Fin.init s)) →ₗ[R] _) : barWordMod R V (n + 1) (Fin.init (Fin.init s)) →ₗ[R] barWordMod R V (n + 1) (Fin.init t)) y) ⊗ₜ[R] extCast (by simp [htail.2.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [Fin.init_def, htail.2.1]) α) (extCast (by simp [htail.2.2.1]) β))) else 0 := by
  dsimp only [barWordTail]; split_ifs with htail; rfl; rfl
private lemma barWordDiffComp_succ_eq (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) : barWordDiffComp R V (n + 1) s t = barWordPre R V n s t + barWordTail R V n s t := rfl
/-- `barWordDiffComp` vanishes whenever `barWeight2 s ≠ barWeight2 t`. -/
theorem barWordDiffComp_eq_zero_of_ne_weight (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) (s : Fin (n + 2) → Fin 2) (t : Fin (n + 1) → Fin 2) (h : barWeight2 s ≠ barWeight2 t) : barWordDiffComp R V n s t = 0 := by
  induction n with
  | zero =>
    refine barWordMod_succ_eq_zero _ fun r α β => ?_
    dsimp only [barWordDiffComp]; split_ifs with h0
    · exfalso; exact h (by simp [barWeight2, Fin.init_def, h0.1, h0.2.1, h0.2.2])
    · rfl
  | succ n ih =>
    rw [barWordDiffComp_succ_eq]
    have h1 : barWordPre R V n s t = 0 := barWordMod_eq_zero _ fun x γ => by
      rw [barWordPre_apply_tmul]; split_ifs with hlast
      · rw [ih _ _ (fun heq => h <| by
          change barWeight2 (Fin.init s) + ((s (Fin.last (n + 2))).val + 1) = barWeight2 (Fin.init t) + ((t (Fin.last (n + 1))).val + 1); rw [heq, hlast]), LinearMap.zero_apply, TensorProduct.zero_tmul]; rfl
      · rfl
    have h2 : barWordTail R V n s t = 0 := barWordMod_succ_eq_zero _ fun y α β => by
      rw [barWordTail_apply_tmul]; split_ifs with htail
      · exfalso; apply h
        change barWeight2 (Fin.init (Fin.init s)) + (((Fin.init s) (Fin.last (n + 1))).val + 1) + ((s (Fin.last (n + 2))).val + 1) = barWeight2 (Fin.init t) + ((t (Fin.last (n + 1))).val + 1); have hl : (Fin.init s) (Fin.last (n + 1)) = s (Fin.last (n + 1)).castSucc := rfl; rw [hl, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2]; rfl
      · rfl
    rw [h1, h2, add_zero]
private lemma extCast_rfl {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {a : ℕ} (h : a = a) (x : ⋀[R]^a M) : extCast h x = x := rfl
private lemma extCast_extCast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ⋀[R]^a M) : extCast h2 (extCast h1 x) = extCast (h1.trans h2) x := by subst h1; subst h2; rfl
private lemma sum_fin_succ {m : ℕ} {A : Type*} [AddCommMonoid A] (f : (Fin (m + 1) → Fin 2) → A) : ∑ u : Fin (m + 1) → Fin 2, f u = ∑ u₀ : Fin m → Fin 2, ∑ c : Fin 2, f (Fin.snoc u₀ c) := by let e : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 := { toFun := fun u => (Fin.init u, u (Fin.last m)), invFun := fun p => Fin.snoc p.1 p.2, left_inv := Fin.snoc_init_self, right_inv := fun p => by ext; simp [Fin.init_snoc]; simp [Fin.snoc_last] }; exact (Fintype.sum_equiv e f (fun p => f (Fin.snoc p.1 p.2)) (fun u => congrArg f (Fin.snoc_init_self u).symm)).trans (Fintype.sum_prod_type _)
private lemma barWordPre_eq_zero_of_ne {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) {s : Fin (n + 3) → Fin 2} {t : Fin (n + 2) → Fin 2} (h : s (Fin.last (n + 2)) ≠ t (Fin.last (n + 1))) : barWordPre R V n s t = 0 := barWordMod_eq_zero _ fun x γ => by rw [barWordPre_apply_tmul, dite_eq_right h]; rfl
private lemma barWordTail_eq_zero_of_ne {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) {s : Fin (n + 3) → Fin 2} {t : Fin (n + 2) → Fin 2} (h : ¬ (Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1)) : barWordTail R V n s t = 0 := barWordMod_succ_eq_zero _ fun y α β => by rw [barWordTail_apply_tmul, dite_eq_right h]; rfl
private lemma barWordDiffComp_zero_eq_zero {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {s : Fin 2 → Fin 2} {t : Fin 1 → Fin 2} (h : ¬(s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1)) : barWordDiffComp R V 0 s t = 0 := barWordMod_succ_eq_zero _ fun _ _ _ => by dsimp only [barWordDiffComp]; rw [dite_eq_right h]; rfl
private lemma barWordMod_sum_apply {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {s : Fin (n + 1) → Fin 2} {P : Type u} [AddCommGroup P] [Module R P] {ι : Type*} (S : Finset ι) (f : ι → barWordMod R V (n + 1) s →ₗ[R] P) (x : barWordMod R V n (Fin.init s)) (γ : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) : (∑ i ∈ S, f i) (x ⊗ₜ[R] γ) = ∑ i ∈ S, f i (x ⊗ₜ[R] γ) := LinearMap.sum_apply _ _ _
private lemma barWordMod_succ_sum_apply {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {s : Fin (n + 2) → Fin 2} {P : Type u} [AddCommGroup P] [Module R P] {ι : Type*} (S : Finset ι) (f : ι → barWordMod R V (n + 2) s →ₗ[R] P) (y : barWordMod R V n (Fin.init (Fin.init s))) (α : ⋀[R]^(((Fin.init s) (Fin.last n)).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last (n + 1))).val + 1) (Module.Dual R V)) : (∑ i ∈ S, f i) ((y ⊗ₜ[R] α) ⊗ₜ[R] β) = ∑ i ∈ S, f i ((y ⊗ₜ[R] α) ⊗ₜ[R] β) := LinearMap.sum_apply _ _ _
private theorem barWordDiffComp_comp_sum (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] : ∀ (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 1) → Fin 2), ∑ u : Fin (n + 2) → Fin 2, (barWordDiffComp R V n u t).comp (barWordDiffComp R V (n + 1) s u) = 0
  | 0, s, t => Finset.sum_eq_zero fun u _ => by
    by_cases h0 : u 0 = 0 ∧ u 1 = 0 ∧ t 0 = 1
    · have hp : barWordPre R V 0 s u = 0 := by
        by_cases hl : s (Fin.last 2) = u (Fin.last 1) <;> [(refine barWordMod_eq_zero _ fun x γ => ?_; rw [barWordPre_apply_tmul, dite_eq_left hl, barWordDiffComp_zero_eq_zero (fun hc => absurd hc.2.2 (by change u 0 = 1 → False; simp [h0.1])), LinearMap.zero_apply, TensorProduct.zero_tmul]; rfl); exact barWordPre_eq_zero_of_ne 0 hl]
      rw [barWordDiffComp_succ_eq, hp, barWordTail_eq_zero_of_ne 0 (fun ht => absurd ht.2.2.2 (by simp [h0.2.1])), add_zero, LinearMap.comp_zero]
    · rw [barWordDiffComp_zero_eq_zero h0, LinearMap.zero_comp]
  | n + 1, s, t => by
    simp_rw [barWordDiffComp_succ_eq, LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
    have hPP : ∑ u : Fin (n + 3) → Fin 2, (barWordPre R V n u t).comp (barWordPre R V (n + 1) s u) = 0 := by
      rw [sum_fin_succ]
      by_cases hst : s (Fin.last (n + 3)) = t (Fin.last (n + 1))
      · have hinner (u₀ : Fin (n + 2) → Fin 2) : (∑ c : Fin 2, (barWordPre R V n (Fin.snoc u₀ c) t).comp (barWordPre R V (n + 1) s (Fin.snoc u₀ c))) = (barWordPre R V n (Fin.snoc u₀ (t (Fin.last (n + 1)))) t).comp (barWordPre R V (n + 1) s (Fin.snoc u₀ (t (Fin.last (n + 1))))) := Finset.sum_eq_single (t (Fin.last (n + 1))) (fun c _ hc => by
            rw [barWordPre_eq_zero_of_ne n (by simpa [Fin.snoc_last] using hc), LinearMap.zero_comp])
            (fun h => absurd (Finset.mem_univ _) h)
        simp_rw [hinner]; refine barWordMod_eq_zero _ fun x γ => ?_; rw [barWordMod_sum_apply]
        have hterm (u₀ : Fin (n + 2) → Fin 2) : ((barWordPre R V n (Fin.snoc u₀ (t (Fin.last (n + 1)))) t).comp (barWordPre R V (n + 1) s (Fin.snoc u₀ (t (Fin.last (n + 1)))))) (x ⊗ₜ[R] γ) = barWordDiffComp R V n u₀ (Fin.init t) (barWordDiffComp R V (n + 1) (Fin.init s) u₀ x) ⊗ₜ[R] extCast (by rw [hst]) γ := by
          erw [LinearMap.comp_apply, barWordPre_apply_tmul, dite_eq_left (by simp [hst]), barWordPre_apply_tmul, dite_eq_left (by simp)]; have hfn : ∀ a b : Fin (n + 2) → Fin 2, a = b → barWordDiffComp R V n a (Fin.init t) (barWordDiffComp R V (n + 1) (Fin.init s) a x) = barWordDiffComp R V n b (Fin.init t) (barWordDiffComp R V (n + 1) (Fin.init s) b x) := by (rintro a b rfl; rfl)
          rw [hfn _ _ (Fin.init_snoc _ _), extCast_extCast]
        simp_rw [hterm]; have hih := LinearMap.congr_fun (barWordDiffComp_comp_sum R V n (Fin.init s) (Fin.init t)) x; simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hih; erw [← TensorProduct.sum_tmul, hih, TensorProduct.zero_tmul]; rfl
      · exact Finset.sum_eq_zero fun u₀ _ => Finset.sum_eq_zero fun c _ => by by_cases hc : c = t (Fin.last (n + 1)) <;> [rw [barWordPre_eq_zero_of_ne (n + 1) (by simpa [Fin.snoc_last, hc] using hst), LinearMap.comp_zero]; rw [barWordPre_eq_zero_of_ne n (by simpa [Fin.snoc_last] using hc), LinearMap.zero_comp]]
    have hTT : ∑ u : Fin (n + 3) → Fin 2, (barWordTail R V n u t).comp (barWordTail R V (n + 1) s u) = 0 := Finset.sum_eq_zero fun u _ => by (by_cases hu : u (Fin.last (n + 2)) = 0 <;> [rw [barWordTail_eq_zero_of_ne (n + 1) (by rintro ⟨_, _, _, h1⟩; simp [hu] at h1), LinearMap.comp_zero]; rw [barWordTail_eq_zero_of_ne n (by rintro ⟨_, _, h2, _⟩; exact hu h2), LinearMap.zero_comp]])
    have hTP : ∑ u : Fin (n + 3) → Fin 2, ((barWordTail R V n u t).comp (barWordPre R V (n + 1) s u) + (barWordPre R V n u t).comp (barWordTail R V (n + 1) s u)) = 0 := by
      rw [Finset.sum_add_distrib]; refine barWordMod_succ_eq_zero _ fun y α β => ?_; erw [LinearMap.add_apply, barWordMod_succ_sum_apply, barWordMod_succ_sum_apply]
      by_cases hc : s (Fin.last (n + 2)).castSucc = 0 ∧ s (Fin.last (n + 3)) = 0 ∧ t (Fin.last (n + 1)) = 1
      · let u₁ : Fin (n + 3) → Fin 2 := Fin.snoc (Fin.snoc (Fin.init t) 0) 0; let u₂ : Fin (n + 3) → Fin 2 := Fin.snoc (Fin.init (Fin.init s)) 1
        rw [Finset.sum_eq_single u₁ (fun u _ hu => by
            by_cases ht : Fin.init (Fin.init u) = Fin.init t ∧ u (Fin.last (n + 1)).castSucc = 0 ∧ u (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1
            · exfalso; apply hu; rw [← Fin.snoc_init_self u, ht.2.2.1, ← Fin.snoc_init_self (Fin.init u)]
              have hl : (Fin.init u) (Fin.last (n + 1)) = u (Fin.last (n + 1)).castSucc := rfl; rw [hl, ht.2.1, ht.1]
            · rw [barWordTail_eq_zero_of_ne n ht, LinearMap.zero_comp]; rfl)
            (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single u₂ (fun u _ hu => by
            by_cases ht : Fin.init (Fin.init s) = Fin.init u ∧ s (Fin.last (n + 2)).castSucc = 0 ∧ s (Fin.last (n + 3)) = 0 ∧ u (Fin.last (n + 2)) = 1
            · exfalso; apply hu; rw [← Fin.snoc_init_self u, ht.2.2.2, ← ht.1]
            · rw [barWordTail_eq_zero_of_ne (n + 1) ht, LinearMap.comp_zero]; rfl)
            (fun h => absurd (Finset.mem_univ _) h)]
        erw [LinearMap.comp_apply, LinearMap.comp_apply]; have hfn1 : ∀ (a b : Fin (n + 1) → Fin 2) (h : a = b), (h ▸ (LinearMap.id : barWordMod R V (n + 1) a →ₗ[R] _) : barWordMod R V (n + 1) a →ₗ[R] barWordMod R V (n + 1) b) (barWordDiffComp R V n (Fin.init (Fin.init s)) a y) = barWordDiffComp R V n (Fin.init (Fin.init s)) b y := by rintro a b rfl; rfl
        have hfn2 : ∀ (p q : Fin (n + 2) → Fin 2) (h : p = q) (z : barWordMod R V (n + 2) p), barWordDiffComp R V n q (Fin.init t) ((h ▸ (LinearMap.id : barWordMod R V (n + 2) p →ₗ[R] _) : barWordMod R V (n + 2) p →ₗ[R] barWordMod R V (n + 2) q) z) = barWordDiffComp R V n p (Fin.init t) z := by rintro p q rfl _; rfl
        have hc1 : (Fin.init s) (Fin.last (n + 2)) = 0 := hc.1
        have hval1 : (barWordTail R V n u₁ t) (barWordPre R V (n + 1) s u₁ ((y ⊗ₜ[R] α) ⊗ₜ[R] β)) = ((-1 : R) ^ (n + 2)) • (barWordDiffComp R V n (Fin.init (Fin.init s)) (Fin.init t) y ⊗ₜ[R] extCast (by simp [hc.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [hc1]) α) (extCast (by simp [hc.2.1]) β))) := by
          erw [barWordPre_apply_tmul, dite_eq_left (by simp [u₁, hc.2.1]), barWordDiffComp_succ_eq, LinearMap.add_apply, barWordPre_apply_tmul, dite_eq_left (by simp [u₁, Fin.init_def, hc.1]), barWordTail_eq_zero_of_ne n (s := Fin.init s) (t := Fin.init u₁) (by
              rintro ⟨_, _, _, h1⟩; dsimp only [u₁] at h1; rw [Fin.init_snoc, Fin.snoc_last] at h1; cases h1), LinearMap.zero_apply, add_zero, barWordTail_apply_tmul, dite_eq_left ⟨by simp [u₁], by simp [u₁], by simp [u₁], hc.2.2⟩, hfn1 _ _ (by simp [u₁])]
          rfl
        have hval2 : barWordPre R V n u₂ t (barWordTail R V (n + 1) s u₂ ((y ⊗ₜ[R] α) ⊗ₜ[R] β)) = ((-1 : R) ^ (n + 3)) • (barWordDiffComp R V n (Fin.init (Fin.init s)) (Fin.init t) y ⊗ₜ[R] extCast (by simp [hc.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [hc1]) α) (extCast (by simp [hc.2.1]) β))) := by (erw [barWordTail_apply_tmul, dite_eq_left ⟨by simp [u₂], hc.1, hc.2.1, by simp [u₂]⟩, map_smul, barWordPre_apply_tmul, dite_eq_left (by simp [u₂, hc.2.2]), hfn2 _ _ (by simp [u₂])]; rfl)
        erw [hval1, hval2, ← add_smul]; have hs : (-1 : R) ^ (n + 2) + (-1 : R) ^ (n + 3) = 0 := by ring
        rw [hs]; exact zero_smul R _
      · have hz1 : ∑ u : Fin (n + 3) → Fin 2, (barWordTail R V n u t).comp (barWordPre R V (n + 1) s u) ((y ⊗ₜ[R] α) ⊗ₜ[R] β) = 0 := Finset.sum_eq_zero fun u _ => by
            erw [LinearMap.comp_apply]
            by_cases ht : Fin.init (Fin.init u) = Fin.init t ∧ u (Fin.last (n + 1)).castSucc = 0 ∧ u (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1
            · erw [barWordPre_apply_tmul]; split_ifs with hlast
              · have hp : barWordDiffComp R V (n + 1) (Fin.init s) (Fin.init u) = 0 := by
                  rw [barWordDiffComp_succ_eq, barWordTail_eq_zero_of_ne n (by
                      rintro ⟨_, _, _, h1⟩; change u (Fin.last (n + 1)).castSucc = 1 at h1
                      simp [ht.2.1] at h1), add_zero]
                  exact barWordPre_eq_zero_of_ne n (fun hlu => hc ⟨by simpa [Fin.init_def, ht.2.1] using hlu, by simpa [ht.2.2.1] using hlast, ht.2.2.2⟩)
                erw [hp, LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]
              · erw [map_zero]
            · rw [barWordTail_eq_zero_of_ne n ht, LinearMap.zero_apply]
        have hz2 : ∑ u : Fin (n + 3) → Fin 2, (barWordPre R V n u t).comp (barWordTail R V (n + 1) s u) ((y ⊗ₜ[R] α) ⊗ₜ[R] β) = 0 := Finset.sum_eq_zero fun u _ => by (erw [LinearMap.comp_apply]; by_cases ht : Fin.init (Fin.init s) = Fin.init u ∧ s (Fin.last (n + 2)).castSucc = 0 ∧ s (Fin.last (n + 3)) = 0 ∧ u (Fin.last (n + 2)) = 1 <;> [rw [barWordPre_eq_zero_of_ne n (fun hlu => hc ⟨ht.2.1, ht.2.2.1, hlu.symm.trans ht.2.2.2⟩), LinearMap.zero_apply]; erw [barWordTail_eq_zero_of_ne (n + 1) ht, LinearMap.zero_apply, map_zero]])
        rw [hz1, hz2, add_zero]
    simp only [hPP, hTT, zero_add, add_zero]; rw [← Finset.sum_add_distrib]; exact (Finset.sum_congr rfl fun u _ => add_comm _ _).trans hTP
end BarWords
section GenericBarComplex
variable {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
/-- Objects of the bar-expanded complex with coefficients in `M : ℕ → ModuleCat.{u} R`. -/
noncomputable abbrev barBRObjGen (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] (M : ℕ → ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R (⋀[R]^2 V)
  | n + 1 => ModuleCat.of R (∀ s : Fin n → Fin 2, barWordMod R V n s ⊗[R] M (barWeight2 s))
/-- Right-action part `d_right` on a single summand `s` for a graded action `act`. -/
noncomputable def barBRRightMapGen (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) (n : ℕ) (s : Fin (n + 1) → Fin 2) : barWordMod R V (n + 1) s ⊗[R] M (barWeight2 s) →ₗ[R] barWordMod R V n (Fin.init s) ⊗[R] M (barWeight2 (Fin.init s)) := ((-1 : R) ^ (n + 1)) • ((TensorProduct.map (LinearMap.id : barWordMod R V n (Fin.init s) →ₗ[R] _) (TensorProduct.lift (act (s (Fin.last n)) (barWeight2 (Fin.init s))))).comp (TensorProduct.assoc R (barWordMod R V n (Fin.init s)) (⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) (M (barWeight2 s))).toLinearMap)
/-- Differentials of the bar-expanded complex with coefficients in `(M, act, d1)`. -/
noncomputable def barBRDiffGen (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) (d1 : M 2 →ₗ[R] ⋀[R]^2 V) : ∀ q : ℕ, barBRObjGen R V M (q + 1) ⟶ barBRObjGen R V M q
  | 0 => ModuleCat.ofHom <| d1.comp <| (TensorProduct.lid R (M 2)).toLinearMap.comp (LinearMap.proj (Fin.elim0 : Fin 0 → Fin 2))
  | 1 => ModuleCat.ofHom <| LinearMap.pi fun t : Fin 0 → Fin 2 => ∑ s : Fin 1 → Fin 2, ((Subsingleton.elim (Fin.init s) t ▸ barBRRightMapGen M act 0 s : barWordMod R V 1 s ⊗[R] M (barWeight2 s) →ₗ[R] barWordMod R V 0 t ⊗[R] M (barWeight2 t))).comp (LinearMap.proj s)
  | n + 2 => ModuleCat.ofHom <| LinearMap.pi fun t : Fin (n + 1) → Fin 2 => (∑ s : Fin (n + 2) → Fin 2, if hw : barWeight2 s = barWeight2 t then (TensorProduct.map (barWordDiffComp R V n s t) (hw ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)))).comp (LinearMap.proj s) else 0) + (∑ s : Fin (n + 2) → Fin 2, if hi : Fin.init s = t then ((hi ▸ barBRRightMapGen M act (n + 1) s : barWordMod R V (n + 2) s ⊗[R] M (barWeight2 s) →ₗ[R] barWordMod R V (n + 1) t ⊗[R] M (barWeight2 t))).comp (LinearMap.proj s) else 0)
private lemma lm_dite_apply {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B] {P : Prop} [Decidable P] (f : P → A →ₗ[R] B) (x : A) : (if h : P then f h else 0) x = if h : P then f h x else 0 := by
  split_ifs <;> rfl
private lemma dite_zero_add {B : Type*} [AddCommMonoid B] {P : Prop} [Decidable P] (a b : P → B) : (if h : P then a h + b h else 0) = (if h : P then a h else 0) + (if h : P then b h else 0) := by
  split_ifs <;> simp
private lemma mCast_mCast (M : ℕ → ModuleCat.{u} R) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (h3 : a = c) (y : M a) : ((h2 ▸ (LinearMap.id : M b →ₗ[R] M b) : M b →ₗ[R] M c)) (((h1 ▸ (LinearMap.id : M a →ₗ[R] M a) : M a →ₗ[R] M b)) y) = ((h3 ▸ (LinearMap.id : M a →ₗ[R] M a) : M a →ₗ[R] M c)) y := by subst h1; subst h2; rfl
private lemma init_snoc_fin {m : ℕ} (t : Fin m → Fin 2) (c : Fin 2) : Fin.init (Fin.snoc (α := fun _ => Fin 2) t c) = t := by ext i; simp [Fin.init_def, Fin.snoc_castSucc]
private lemma barWordDiffComp_zero_tmul {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (s : Fin 2 → Fin 2) (t : Fin 1 → Fin 2) (h : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1) (r : barWordMod R V 0 (Fin.init (Fin.init s))) (α : ⋀[R]^(((Fin.init s) (Fin.last 0)).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last 1)).val + 1) (Module.Dual R V)) : barWordDiffComp R V 0 s t ((r ⊗ₜ[R] α : barWordMod R V 1 (Fin.init s)) ⊗ₜ[R] β) = (-1 : R) • (r ⊗ₜ[R] extCast (by simp [h.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [Fin.init_def, h.1]) α) (extCast (by simp [h.2.1]) β))) := by dsimp only [barWordDiffComp]; rw [dite_eq_left h]; rfl
private lemma barBRRightMapGen_snoc_tmul (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) {n : ℕ} {t : Fin n → Fin 2} {u : Fin (n + 1) → Fin 2} (ht : Fin.init u = t) {c : Fin 2} (hc : u (Fin.last n) = c) {ks : ℕ} (hwt : ks = barWeight2 u) (hwk : ks = barWeight2 t + (c.val + 1)) (z : barWordMod R V n t) (γ : ⋀[R]^(c.val + 1) (Module.Dual R V)) (y : M ks) : (ht ▸ barBRRightMapGen M act n u) ((((ht.symm ▸ (LinearMap.id : barWordMod R V n t →ₗ[R] _) : barWordMod R V n t →ₗ[R] barWordMod R V n (Fin.init u)) z) ⊗ₜ[R] extCast (by rw [hc]) γ) ⊗ₜ[R] ((hwt ▸ (LinearMap.id : M ks →ₗ[R] M ks) : M ks →ₗ[R] M (barWeight2 u)) y)) = ((-1 : R) ^ (n + 1)) • (z ⊗ₜ[R] act c (barWeight2 t) γ ((hwk ▸ (LinearMap.id : M ks →ₗ[R] M ks) : M ks →ₗ[R] M (barWeight2 t + (c.val + 1))) y)) := by subst ht; subst hc; subst hwt; simp only [extCast_rfl]; rfl
private lemma pi_eq_sum_single {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, AddCommMonoid (A i)] (x : ∀ i, A i) : x = ∑ i, Pi.single i (x i) := by ext i; simp [Finset.sum_apply]
private lemma barBRRightMapGen_tmul (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) (n : ℕ) (s : Fin (n + 1) → Fin 2) (w : barWordMod R V n (Fin.init s)) (α : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) (y : M (barWeight2 s)) : barBRRightMapGen M act n s (((w ⊗ₜ[R] α : barWordMod R V (n + 1) s)) ⊗ₜ[R] y) = ((-1 : R) ^ (n + 1)) • (w ⊗ₜ[R] act (s (Fin.last n)) (barWeight2 (Fin.init s)) α y) := rfl
private lemma mCast_eq (M : ℕ → ModuleCat.{u} R) {a b : ℕ} (h : a = b) (y : M a) : ((h ▸ (LinearMap.id : M a →ₗ[R] M a) : M a →ₗ[R] M b)) y = h ▸ y := by subst h; rfl
private lemma barBR_tail_cancel (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) (hassoc : ∀ (k : ℕ) (α β : ⋀[R]^1 (Module.Dual R V)) (y : M (k + 2)), act 0 k α (act 0 (k + 1) β y) = act 1 k (wedge11 _ α β) y) {W : Type u} [AddCommGroup W] [Module R W] (w : W) (m k : ℕ) {a b : Fin 2} (ha : a = 0) (hb : b = 0) (hw : k + (a.val + 1) + (b.val + 1) = k + ((1 : Fin 2).val + 1)) (α : ⋀[R]^(a.val + 1) (Module.Dual R V)) (β : ⋀[R]^(b.val + 1) (Module.Dual R V)) (y : M (k + (a.val + 1) + (b.val + 1))) : ((-1 : R) ^ m * (-1 : R) ^ m) • (w ⊗ₜ[R] act (1 : Fin 2) k (wedge11 (Module.Dual R V) (extCast (by simp [ha]) α) (extCast (by simp [hb]) β)) (hw ▸ y)) + ((-1 : R) ^ (m + 1) * (-1 : R) ^ m) • (w ⊗ₜ[R] act a k α (act b (k + (a.val + 1)) β y)) = 0 := by
  subst ha; subst hb; simp only [Fin.val_zero, Nat.reduceAdd, extCast_rfl, hassoc, ← add_smul]; have hs : (-1 : R) ^ m * (-1 : R) ^ m + (-1 : R) ^ (m + 1) * (-1 : R) ^ m = 0 := by ring
  rw [hs, zero_smul]
private lemma act_cast (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) {k₁ k₂ : ℕ} (hk : k₁ = k₂) {a b : Fin 2} (hab : a = b) (hw : k₁ + (a.val + 1) = k₂ + (b.val + 1)) (β : ⋀[R]^(a.val + 1) (Module.Dual R V)) (y : M (k₁ + (a.val + 1))) : ((hk ▸ (LinearMap.id : M k₁ →ₗ[R] M k₁) : M k₁ →ₗ[R] M k₂) (act a k₁ β y)) = act b k₂ (extCast (by rw [hab]) β) ((hw ▸ (LinearMap.id : M (k₁ + (a.val + 1)) →ₗ[R] M (k₁ + (a.val + 1))) : M (k₁ + (a.val + 1)) →ₗ[R] M (k₂ + (b.val + 1))) y) := by subst hk; subst hab; simp only [extCast_rfl]; rfl
private lemma barBR_pre_cancel (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) {n : ℕ} (s : Fin (n + 3) → Fin 2) (t : Fin (n + 1) → Fin 2) (u : Fin (n + 2) → Fin 2) (ht : Fin.init u = t) (hl : s (Fin.last (n + 2)) = u (Fin.last (n + 1))) (hw2 : barWeight2 (Fin.init s) = barWeight2 t) (hw1 : barWeight2 s = barWeight2 u) (w : barWordMod R V (n + 2) (Fin.init s)) (β : ⋀[R]^((s (Fin.last (n + 2))).val + 1) (Module.Dual R V)) (y : M (barWeight2 s)) : (ht ▸ barBRRightMapGen M act (n + 1) u) (barWordPre R V n s u (w ⊗ₜ[R] β) ⊗ₜ[R] ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)) y)) + (TensorProduct.map (barWordDiffComp R V n (Fin.init s) t) (hw2 ▸ (LinearMap.id : M (barWeight2 (Fin.init s)) →ₗ[R] M (barWeight2 (Fin.init s))) : M (barWeight2 (Fin.init s)) →ₗ[R] M (barWeight2 t))) (barBRRightMapGen M act (n + 2) s ((w ⊗ₜ[R] β) ⊗ₜ[R] y)) = 0 := by
  have h1 : barWordPre R V n s u (w ⊗ₜ[R] β) = barWordDiffComp R V n (Fin.init s) (Fin.init u) w ⊗ₜ[R] extCast (by rw [hl]) β := by (rw [barWordPre_apply_tmul, dite_eq_left hl])
  erw [h1, barBRRightMapGen_tmul M act (n + 2) s w β y, map_smul, TensorProduct.map_tmul]; subst ht; erw [barBRRightMapGen_tmul M act (n + 1) u (barWordDiffComp R V n (Fin.init s) (Fin.init u) w) (extCast (by rw [hl]) β) _, ← act_cast M act hw2 hl hw1 β y, ← add_smul]; have hs : (-1 : R) ^ (n + 2) + (-1 : R) ^ (n + 3) = 0 := by ring
  rw [hs, zero_smul]
/-- General `d ∘ d = 0` criterion for `barBRDiffGen` from associativity and vanishing of `d₁ ∘ act`. -/
theorem barBRDiffGen_comp (M : ℕ → ModuleCat.{u} R) (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k)) (d1 : M 2 →ₗ[R] ⋀[R]^2 V) (hassoc : ∀ (k : ℕ) (α β : ⋀[R]^1 (Module.Dual R V)) (y : M (k + 2)), act 0 k α (act 0 (k + 1) β y) = act 1 k (wedge11 _ α β) y) (hvanish : ∀ (s t : Fin 2) (_ : 3 ≤ (s.val + 1) + (t.val + 1)) (k : ℕ) (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (β : ⋀[R]^(t.val + 1) (Module.Dual R V)) (y : M (k + (s.val + 1) + (t.val + 1))), act s k α (act t (k + (s.val + 1)) β y) = 0) (hd1 : ∀ (s : Fin 2) (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (y : M (2 + (s.val + 1))), d1 (act s 2 α y) = 0) (q : ℕ) : barBRDiffGen M act d1 (q + 1) ≫ barBRDiffGen M act d1 q = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_); have hx : (x : ∀ s : Fin (q + 1) → Fin 2, barWordMod R V (q + 1) s ⊗[R] M (barWeight2 s)) = ∑ s : Fin (q + 1) → Fin 2, Pi.single s (x s) := pi_eq_sum_single x; rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, hx, map_sum, map_sum]; refine Finset.sum_eq_zero (M := ↑(barBRObjGen R V M q)) fun s _ => ?_
  induction x s using TensorProduct.inductionOn with
  | tmul w y =>
    cases q with
    | zero =>
      have h1 : ((barBRDiffGen M act d1 1).hom (Pi.single s (w ⊗ₜ[R] y))) Fin.elim0 = (Subsingleton.elim (Fin.init s) Fin.elim0 ▸ barBRRightMapGen M act 0 s) (w ⊗ₜ[R] y) := by (dsimp only [barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [Pi.single_eq_of_ne hs', map_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same])
      change d1 ((TensorProduct.lid R (M 2)) (((barBRDiffGen M act d1 1).hom (Pi.single s (w ⊗ₜ[R] y))) Fin.elim0)) = 0; erw [h1]; have h0 : ∀ (t : Fin 0 → Fin 2) (ht : Fin.init s = t) (w : barWordMod R V 1 s), d1 ((TensorProduct.lid R (M 2)) ((ht ▸ barBRRightMapGen M act 0 s) (w ⊗ₜ[R] y))) = 0 := by (intro t ht w; subst ht; refine LinearMap.congr_fun (barWordMod_eq_zero ((d1.comp ((TensorProduct.lid R (M 2)).toLinearMap.comp (barBRRightMapGen M act 0 s))).comp ((TensorProduct.mk R (barWordMod R V 1 s) (M (barWeight2 s))).flip y)) fun r α => ?_) w; change d1 ((TensorProduct.lid R (M 2)) (barBRRightMapGen M act 0 s ((r ⊗ₜ[R] α) ⊗ₜ[R] y))) = 0; rw [barBRRightMapGen_tmul]; erw [LinearEquiv.map_smul]; rw [map_smul]; erw [TensorProduct.lid_tmul, map_smul, hd1 (s (Fin.last 0)) α y, smul_zero, smul_zero])
      exact h0 Fin.elim0 (Subsingleton.elim _ _) w
    | succ q =>
      refine funext fun t => ?_
      cases q with
      | zero =>
        let G : barWordMod R V 2 s →ₗ[R] barWordMod R V 0 t ⊗[R] M (barWeight2 t) := { toFun := fun w => ((barBRDiffGen M act d1 1).hom ((barBRDiffGen M act d1 2).hom (Pi.single s (w ⊗ₜ[R] y)))) t, map_add' := fun a b => by simp [TensorProduct.add_tmul, Pi.single_add], map_smul' := fun r a => by (dsimp only; rw [← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul]; rfl) }
        refine LinearMap.congr_fun (barWordMod_succ_eq_zero G fun r α β => ?_) w; let w₀ : barWordMod R V 2 s := (r ⊗ₜ[R] α : barWordMod R V 1 (Fin.init s)) ⊗ₜ[R] β; let v : ∀ s' : Fin 2 → Fin 2, barWordMod R V 2 s' ⊗[R] M (barWeight2 s') := Pi.single s (w₀ ⊗ₜ[R] y); have hvne {s' : Fin 2 → Fin 2} (hs' : s' ≠ s) : v s' = 0 := Pi.single_eq_of_ne hs' _; have hvs : v s = w₀ ⊗ₜ[R] y := Pi.single_eq_same s _; change ((barBRDiffGen M act d1 1).hom ((barBRDiffGen M act d1 2).hom v)) t = 0
        have hv : (barBRDiffGen M act d1 2).hom v = fun u : Fin 1 → Fin 2 =>
            (if hw : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V 0 s u) ((hw ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) + (if hi : Fin.init s = u then (hi ▸ barBRRightMapGen M act 1 s) (w₀ ⊗ₜ[R] y) else 0) := by
          ext u; dsimp only [barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.add_apply, lm_dite_apply, LinearMap.comp_apply, LinearMap.proj_apply]
          congr 1 <;> ·
            rw [Finset.sum_eq_single s (fun s' _ hs' => by
              split_ifs
              · rw [hvne hs', map_zero]
              · rfl) (fun h => absurd (Finset.mem_univ _) h)]
            split_ifs <;> [rw [hvs]; rfl]
        erw [hv]; dsimp only [barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_add, Finset.sum_add_distrib]; have ht : Fin.init (Fin.init s) = t := Subsingleton.elim _ _; subst ht
        have hRR : ∑ u : Fin 1 → Fin 2, (Subsingleton.elim (Fin.init u) (Fin.init (Fin.init s)) ▸ barBRRightMapGen M act 0 u) (if hi : Fin.init s = u then (hi ▸ barBRRightMapGen M act 1 s) (w₀ ⊗ₜ[R] y) else 0) = ((-1 : R) ^ 2 * (-1 : R) ^ 1) • (r ⊗ₜ[R] act ((Fin.init s) (Fin.last 0)) (barWeight2 (Fin.init (Fin.init s))) α (act (s (Fin.last 1)) (barWeight2 (Fin.init s)) β y)) := by
          rw [Finset.sum_eq_single (Fin.init s) (fun u _ hu => by
              rw [dite_eq_right (Ne.symm hu), map_zero]) (fun h => absurd (Finset.mem_univ _) h), dite_eq_left rfl]
          dsimp only [w₀]; erw [barBRRightMapGen_tmul M act 1 s (r ⊗ₜ[R] α) β y, map_smul, barBRRightMapGen_tmul M act 0 (Fin.init s) r α _, smul_smul, mul_comm]
        by_cases h0 : s 0 = 0 ∧ s 1 = 0
        · have hs0 : (Fin.init s) 0 = 0 := h0.1
          have hBR : ∑ u : Fin 1 → Fin 2, (Subsingleton.elim (Fin.init u) (Fin.init (Fin.init s)) ▸ barBRRightMapGen M act 0 u) (if hw : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V 0 s u) ((hw ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) = ((-1 : R) ^ 1 * (-1 : R) ^ 1) • (r ⊗ₜ[R] act (1 : Fin 2) (barWeight2 (Fin.init (Fin.init s))) (wedge11 (Module.Dual R V) (extCast (by simp [hs0]) α) (extCast (by simp [h0.2]) β)) ((by simp [barWeight2, h0.1, h0.2] : barWeight2 (Fin.init (Fin.init s)) + ((s (Fin.last 0).castSucc).val + 1) + ((s (Fin.last 1)).val + 1) = barWeight2 (Fin.init (Fin.init s)) + ((1 : Fin 2).val + 1)) ▸ y)) := by
            let u₁ : Fin 1 → Fin 2 := fun _ => 1
            rw [Finset.sum_eq_single u₁ (fun u _ hu => by
                split_ifs with hw
                · have h0' : barWordDiffComp R V 0 s u = 0 := barWordDiffComp_zero_eq_zero fun h =>
                    hu (funext fun i => by fin_cases i; exact h.2.2)
                  erw [h0', TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]
                · rw [map_zero]) (fun h => absurd (Finset.mem_univ _) h)]
            have hw1 : barWeight2 s = barWeight2 u₁ := by (simp [barWeight2, Fin.init_def, h0.1, h0.2, u₁])
            rw [dite_eq_left hw1]; have hcomp : barWordDiffComp R V 0 s u₁ w₀ = (-1 : R) • (r ⊗ₜ[R] extCast (by simp [u₁]) (wedge11 (Module.Dual R V) (extCast (by simp [hs0]) α) (extCast (by simp [h0.2]) β))) := barWordDiffComp_zero_tmul s u₁ ⟨h0.1, h0.2, rfl⟩ r α β; have h0id : ∀ (a b : Fin 0 → Fin 2) (h : a = b) (x : barWordMod R V 0 a), (h ▸ (LinearMap.id : barWordMod R V 0 a →ₗ[R] _) : barWordMod R V 0 a →ₗ[R] barWordMod R V 0 b) x = x := by (rintro a b rfl x; rfl)
            have hbr := barBRRightMapGen_snoc_tmul M act (Subsingleton.elim (Fin.init u₁) _) (by simp [u₁] : u₁ (Fin.last 0) = 1) hw1 (by simp [barWeight2, hs0, h0.2]) r (wedge11 (Module.Dual R V) (extCast (by simp [hs0]) α) (extCast (by simp [h0.2]) β)) y; rw [h0id _ _ _ r] at hbr; rw [TensorProduct.map_tmul, hcomp]; erw [← TensorProduct.smul_tmul', map_smul, hbr, smul_smul, mCast_eq]; simp only [zero_add, pow_one]; rfl
          rw [hBR, hRR]; exact barBR_tail_cancel M act hassoc r 1 (barWeight2 (Fin.init (Fin.init s))) h0.1 h0.2 _ α β y
        · have hBR : ∑ u : Fin 1 → Fin 2, (Subsingleton.elim (Fin.init u) (Fin.init (Fin.init s)) ▸ barBRRightMapGen M act 0 u) (if hw : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V 0 s u) ((hw ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) = 0 := Finset.sum_eq_zero fun u _ => by
              split_ifs with hw <;> [erw [barWordDiffComp_zero_eq_zero (fun hc => h0 ⟨hc.1, hc.2.1⟩), TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]; rw [map_zero]]
          have h3 : 3 ≤ (((Fin.init s) (Fin.last 0)).val + 1) + ((s (Fin.last 1)).val + 1) := by
            have := (s 0).isLt; have := (s 1).isLt; have : (s 0).val ≠ 0 ∨ (s 1).val ≠ 0 := by (contrapose! h0; exact ⟨Fin.ext h0.1, Fin.ext h0.2⟩)
            change 3 ≤ ((s 0).val + 1) + ((s 1).val + 1); omega
          rw [hBR, hRR]; simp only [zero_add]
          exact smul_eq_zero_of_right _ (by
            erw [hvanish ((Fin.init s) (Fin.last 0)) (s (Fin.last 1)) h3 (barWeight2 (Fin.init (Fin.init s))) α β y, TensorProduct.tmul_zero])
      | succ n =>
        let G : barWordMod R V (n + 3) s →ₗ[R] barWordMod R V (n + 1) t ⊗[R] M (barWeight2 t) := { toFun := fun w => ((barBRDiffGen M act d1 (n + 2)).hom ((barBRDiffGen M act d1 (n + 3)).hom (Pi.single s (w ⊗ₜ[R] y)))) t, map_add' := fun a b => by simp [TensorProduct.add_tmul, Pi.single_add], map_smul' := fun r a => by (dsimp only; rw [← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul]; rfl) }
        refine LinearMap.congr_fun (barWordMod_succ_eq_zero G fun z α β => ?_) w; let w₀ : barWordMod R V (n + 3) s := (z ⊗ₜ[R] α : barWordMod R V (n + 2) (Fin.init s)) ⊗ₜ[R] β; let v : ∀ s' : Fin (n + 3) → Fin 2, barWordMod R V (n + 3) s' ⊗[R] M (barWeight2 s') := Pi.single s (w₀ ⊗ₜ[R] y); have hvne {s' : Fin (n + 3) → Fin 2} (hs' : s' ≠ s) : v s' = 0 := Pi.single_eq_of_ne hs' _; have hvs : v s = w₀ ⊗ₜ[R] y := Pi.single_eq_same s _; change ((barBRDiffGen M act d1 (n + 2)).hom ((barBRDiffGen M act d1 (n + 3)).hom v)) t = 0
        have hv : (barBRDiffGen M act d1 (n + 3)).hom v = fun u : Fin (n + 2) → Fin 2 =>
            (if hw : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V (n + 1) s u) ((hw ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) + (if hi : Fin.init s = u then (hi ▸ barBRRightMapGen M act (n + 2) s) (w₀ ⊗ₜ[R] y) else 0) := by
          ext u; dsimp only [barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.add_apply, lm_dite_apply, LinearMap.comp_apply, LinearMap.proj_apply]
          congr 1 <;> ·
            rw [Finset.sum_eq_single s (fun s' _ hs' => by
              split_ifs
              · rw [hvne hs', map_zero]
              · rfl) (fun h => absurd (Finset.mem_univ _) h)]
            split_ifs <;> [rw [hvs]; rfl]
        erw [hv]; dsimp only [barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.add_apply, lm_dite_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_add, dite_zero_add, Finset.sum_add_distrib]
        have hBB : ∑ u : Fin (n + 2) → Fin 2, (if hw2 : barWeight2 u = barWeight2 t then (TensorProduct.map (barWordDiffComp R V n u t) ((hw2 ▸ (LinearMap.id : M (barWeight2 u) →ₗ[R] M (barWeight2 u)) : M (barWeight2 u) →ₗ[R] M (barWeight2 t)))) (if hw1 : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V (n + 1) s u) ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) else 0) = 0 := by
          by_cases hst : barWeight2 s = barWeight2 t
          · have hterm (u : Fin (n + 2) → Fin 2) : (if hw2 : barWeight2 u = barWeight2 t then (TensorProduct.map (barWordDiffComp R V n u t) ((hw2 ▸ (LinearMap.id : M (barWeight2 u) →ₗ[R] M (barWeight2 u)) : M (barWeight2 u) →ₗ[R] M (barWeight2 t)))) (if hw1 : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V (n + 1) s u) ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) else 0) = ((barWordDiffComp R V n u t).comp (barWordDiffComp R V (n + 1) s u)) w₀ ⊗ₜ[R] ((hst ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 t)) y) := by
              by_cases hw1 : barWeight2 s = barWeight2 u
              · have hw2 : barWeight2 u = barWeight2 t := hw1.symm.trans hst; rw [dite_eq_left hw2, dite_eq_left hw1, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.comp_apply, mCast_mCast M hw1 hw2 hst y]
              · split_ifs
                · rw [map_zero, barWordDiffComp_eq_zero_of_ne_weight R V (n + 1) s u hw1, LinearMap.comp_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
                · rw [barWordDiffComp_eq_zero_of_ne_weight R V (n + 1) s u hw1, LinearMap.comp_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
            simp_rw [hterm]; have hsum := LinearMap.congr_fun (barWordDiffComp_comp_sum R V n s t) w₀; simp only [LinearMap.sum_apply, LinearMap.zero_apply] at hsum; rw [← TensorProduct.sum_tmul, hsum, TensorProduct.zero_tmul]
          · exact Finset.sum_eq_zero fun u _ => by
              split_ifs with hw2 hw1 <;> [exact absurd (hw1.trans hw2) hst; rw [map_zero]; rfl]
        have hBR : ∑ u : Fin (n + 2) → Fin 2, (if hi2 : Fin.init u = t then (hi2 ▸ barBRRightMapGen M act (n + 1) u) (if hw1 : barWeight2 s = barWeight2 u then (TensorProduct.map (barWordDiffComp R V (n + 1) s u) ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 u)))) (w₀ ⊗ₜ[R] y) else 0) else 0) = (∑ c : Fin 2, if hw1 : barWeight2 s = barWeight2 (Fin.snoc t c) then (init_snoc_fin t c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc t c)) (barWordPre R V n s (Fin.snoc t c) w₀ ⊗ₜ[R] ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc t c))) y)) else 0) + (∑ c : Fin 2, if hw1 : barWeight2 s = barWeight2 (Fin.snoc t c) then (init_snoc_fin t c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc t c)) (barWordTail R V n s (Fin.snoc t c) w₀ ⊗ₜ[R] ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc t c))) y)) else 0) := by
          rw [sum_fin_succ, Finset.sum_eq_single t (fun u₀ _ hu₀ => Finset.sum_eq_zero fun c _ => by
              rw [dite_eq_right (by simpa [Fin.init_snoc] using hu₀)])
            (fun h => absurd (Finset.mem_univ _) h), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_; rw [dite_eq_left (init_snoc_fin t c)]; split_ifs with hw1 <;> [rw [barWordDiffComp_succ_eq, TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.add_tmul, map_add]; simp only [map_zero, add_zero]]
        have hpre : (∑ c : Fin 2, if hw1 : barWeight2 s = barWeight2 (Fin.snoc t c) then (init_snoc_fin t c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc t c)) (barWordPre R V n s (Fin.snoc t c) w₀ ⊗ₜ[R] ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc t c))) y)) else 0) + (∑ u : Fin (n + 2) → Fin 2, if hw2 : barWeight2 u = barWeight2 t then (TensorProduct.map (barWordDiffComp R V n u t) ((hw2 ▸ (LinearMap.id : M (barWeight2 u) →ₗ[R] M (barWeight2 u)) : M (barWeight2 u) →ₗ[R] M (barWeight2 t)))) (if hi1 : Fin.init s = u then (hi1 ▸ barBRRightMapGen M act (n + 2) s) (w₀ ⊗ₜ[R] y) else 0) else 0) = 0 := by
          rw [Finset.sum_eq_single (Fin.init s) (fun u _ hu => by
              by_cases hi1 : Fin.init s = u
              · exact absurd hi1 (Ne.symm hu)
              · rw [dite_eq_right hi1]; split_ifs <;> simp)
            (fun h => absurd (Finset.mem_univ _) h), dite_eq_left rfl]
          by_cases hw2 : barWeight2 (Fin.init s) = barWeight2 t
          · let u₀ : Fin (n + 2) → Fin 2 := Fin.snoc t (s (Fin.last (n + 2))); have hw1 : barWeight2 s = barWeight2 u₀ := by (change barWeight2 (Fin.init s) + ((s (Fin.last (n + 2))).val + 1) = barWeight2 (Fin.init u₀) + ((u₀ (Fin.last (n + 1))).val + 1); dsimp only [u₀]; rw [init_snoc_fin, Fin.snoc_last, hw2])
            rw [Finset.sum_eq_single (s (Fin.last (n + 2))) (fun c _ hc => by
                split_ifs with hwc
                · rw [barWordPre_eq_zero_of_ne n (by erw [Fin.snoc_last]; exact hc.symm), LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]
                · rfl) (fun h => absurd (Finset.mem_univ _) h), dite_eq_left hw1, dite_eq_left hw2]
            exact barBR_pre_cancel M act s t u₀ (init_snoc_fin _ _) (by dsimp only [u₀]; rw [Fin.snoc_last]) hw2 hw1 (z ⊗ₜ[R] α) β y
          · rw [dite_eq_right hw2, add_zero]
            exact Finset.sum_eq_zero fun c _ => by
              split_ifs with hwc
              · have hp0 : barWordPre R V n s (Fin.snoc t c) w₀ = 0 := by
                  dsimp only [w₀]; erw [barWordPre_apply_tmul]; split_ifs with hl
                  · have hcomp0 : barWordDiffComp R V n (Fin.init s) (Fin.init (Fin.snoc (α := fun _ => Fin 2) t c)) = 0 := barWordDiffComp_eq_zero_of_ne_weight R V n (Fin.init s) _ (by rw [init_snoc_fin]; exact hw2); erw [hcomp0, LinearMap.zero_apply, TensorProduct.zero_tmul]; rfl
                  · rfl
                rw [hp0, TensorProduct.zero_tmul, map_zero]
              · rfl
        have htail : (∑ c : Fin 2, if hw1 : barWeight2 s = barWeight2 (Fin.snoc t c) then (init_snoc_fin t c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc t c)) (barWordTail R V n s (Fin.snoc t c) w₀ ⊗ₜ[R] ((hw1 ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc t c))) y)) else 0) + (∑ u : Fin (n + 2) → Fin 2, if hi2 : Fin.init u = t then (hi2 ▸ barBRRightMapGen M act (n + 1) u) (if hi1 : Fin.init s = u then (hi1 ▸ barBRRightMapGen M act (n + 2) s) (w₀ ⊗ₜ[R] y) else 0) else 0) = 0 := by
          rw [Finset.sum_eq_single (Fin.init s) (fun u _ hu => by
              by_cases hi1 : Fin.init s = u
              · exact absurd hi1 (Ne.symm hu)
              · rw [dite_eq_right hi1]; split_ifs <;> simp)
            (fun h => absurd (Finset.mem_univ _) h), dite_eq_left rfl]
          by_cases hi2 : Fin.init (Fin.init s) = t
          · subst hi2; have hRR : (dite (Fin.init (Fin.init s) = Fin.init (Fin.init s)) (fun hi2 => (hi2 ▸ barBRRightMapGen M act (n + 1) (Fin.init s)) (barBRRightMapGen M act (n + 2) s (w₀ ⊗ₜ[R] y))) fun _ => 0) = ((-1 : R) ^ (n + 3) * (-1 : R) ^ (n + 2)) • (z ⊗ₜ[R] act ((Fin.init s) (Fin.last (n + 1))) (barWeight2 (Fin.init (Fin.init s))) α (act (s (Fin.last (n + 2))) (barWeight2 (Fin.init s)) β y)) := by (rw [dite_eq_left rfl]; dsimp only [w₀]; erw [barBRRightMapGen_tmul M act (n + 2) s (z ⊗ₜ[R] α) β y, map_smul, barBRRightMapGen_tmul M act (n + 1) (Fin.init s) z α _, smul_smul, mul_comm])
            by_cases h0 : s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0
            · have hs0 : (Fin.init s) (Fin.last (n + 1)) = 0 := h0.1; let u₁ := Fin.snoc (Fin.init (Fin.init s)) (1 : Fin 2); have hw1 : barWeight2 s = barWeight2 u₁ := by (change barWeight2 (Fin.init (Fin.init s)) + (((Fin.init s) (Fin.last (n + 1))).val + 1) + ((s (Fin.last (n + 2))).val + 1) = barWeight2 (Fin.init u₁) + ((u₁ (Fin.last (n + 1))).val + 1); dsimp only [u₁]; rw [init_snoc_fin, Fin.snoc_last]; simp [hs0, h0.2])
              have hwk : barWeight2 s = barWeight2 (Fin.init (Fin.init s)) + ((1 : Fin 2).val + 1) := by (change barWeight2 (Fin.init (Fin.init s)) + (((Fin.init s) (Fin.last (n + 1))).val + 1) + ((s (Fin.last (n + 2))).val + 1) = _; simp [hs0, h0.2])
              have hT : (∑ c : Fin 2, if hw1' : barWeight2 s = barWeight2 (Fin.snoc (Fin.init (Fin.init s)) c) then (init_snoc_fin (Fin.init (Fin.init s)) c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc (Fin.init (Fin.init s)) c)) (barWordTail R V n s (Fin.snoc (Fin.init (Fin.init s)) c) w₀ ⊗ₜ[R] ((hw1' ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc (Fin.init (Fin.init s)) c))) y)) else 0) = ((-1 : R) ^ (n + 2) * (-1 : R) ^ (n + 2)) • (z ⊗ₜ[R] act (1 : Fin 2) (barWeight2 (Fin.init (Fin.init s))) (wedge11 (Module.Dual R V) (extCast (by simp [hs0]) α) (extCast (by simp [h0.2]) β)) (hwk ▸ y)) := by
                rw [Finset.sum_eq_single (1 : Fin 2) (fun c _ hc => by
                    split_ifs with hwc
                    · rw [barWordTail_eq_zero_of_ne n (fun ht => hc (by erw [Fin.snoc_last] at ht; exact ht.2.2.2)), LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]
                    · rfl) (fun h => absurd (Finset.mem_univ _) h), dite_eq_left hw1]
                have htail : barWordTail R V n s u₁ w₀ = ((-1 : R) ^ (n + 2)) • (((init_snoc_fin (Fin.init (Fin.init s)) 1).symm ▸ (LinearMap.id : barWordMod R V (n + 1) (Fin.init (Fin.init s)) →ₗ[R] _) : barWordMod R V (n + 1) (Fin.init (Fin.init s)) →ₗ[R] barWordMod R V (n + 1) (Fin.init u₁)) z ⊗ₜ[R] extCast (by dsimp only [u₁]; rw [Fin.snoc_last]; rfl) (wedge11 (Module.Dual R V) (extCast (by simp [hs0]) α) (extCast (by simp [h0.2]) β))) := by (dsimp only [w₀]; erw [barWordTail_apply_tmul, dite_eq_left ⟨(init_snoc_fin _ _).symm, h0.1, h0.2, by simp [u₁]⟩])
                erw [htail, ← TensorProduct.smul_tmul', map_smul, barBRRightMapGen_snoc_tmul M act (init_snoc_fin _ _) (Fin.snoc_last 1 _) hw1 hwk z _ y, smul_smul, mCast_eq]
              rw [hT, hRR]; exact barBR_tail_cancel M act hassoc z (n + 2) (barWeight2 (Fin.init (Fin.init s)))
                hs0 h0.2 hwk α β y
            · have hT : (∑ c : Fin 2, if hw1' : barWeight2 s = barWeight2 (Fin.snoc (Fin.init (Fin.init s)) c) then (init_snoc_fin (Fin.init (Fin.init s)) c ▸ barBRRightMapGen M act (n + 1) (Fin.snoc (Fin.init (Fin.init s)) c)) (barWordTail R V n s (Fin.snoc (Fin.init (Fin.init s)) c) w₀ ⊗ₜ[R] ((hw1' ▸ (LinearMap.id : M (barWeight2 s) →ₗ[R] M (barWeight2 s)) : M (barWeight2 s) →ₗ[R] M (barWeight2 (Fin.snoc (Fin.init (Fin.init s)) c))) y)) else 0) = 0 := Finset.sum_eq_zero fun c _ => by
                  split_ifs with hwc <;> [rw [barWordTail_eq_zero_of_ne n (fun ht => h0 ⟨ht.2.1, ht.2.2.1⟩), LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]; rfl]
              have h3 : 3 ≤ (((Fin.init s) (Fin.last (n + 1))).val + 1) + ((s (Fin.last (n + 2))).val + 1) := by
                have hfl : (Fin.init s) (Fin.last (n + 1)) = s (Fin.last (n + 1)).castSucc := rfl; rw [hfl]; have := (s (Fin.last (n + 1)).castSucc).isLt; have := (s (Fin.last (n + 2))).isLt; have : (s (Fin.last (n + 1)).castSucc).val ≠ 0 ∨ (s (Fin.last (n + 2))).val ≠ 0 := by (contrapose! h0; exact ⟨Fin.ext h0.1, Fin.ext h0.2⟩)
                omega
              rw [hT, hRR, zero_add]; erw [hvanish _ _ h3 (barWeight2 (Fin.init (Fin.init s))) α β y, TensorProduct.tmul_zero, smul_zero]
          · rw [dite_eq_right hi2, add_zero]; exact Finset.sum_eq_zero fun c _ => by split_ifs with hwc <;> [rw [barWordTail_eq_zero_of_ne n (fun ht => hi2 (ht.1.trans (init_snoc_fin t c))), LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero]; rfl]
        rw [hBB, hBR, zero_add, ← add_assoc, add_comm (∑ x, _), add_assoc, add_add_add_comm, hpre, htail, zero_add]
  | add _ _ ha hb => simp only [Pi.single_add, map_add, ha, hb, add_zero]
end GenericBarComplex
section BarBRComplex
variable {R F V : Type u} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup V] [Module R V]
/-- Objects of `R(det(φ))`. -/
noncomputable abbrev barBRObj (R V F : Type u) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup F] [Module R F] : ℕ → ModuleCat.{u} R := barBRObjGen R V (fun k => ModuleCat.of R (⋀[R]^k F))
/-- Differentials of `R(det(φ))`. -/
noncomputable def barBRDiff (φ : F →ₗ[R] V) : ∀ q : ℕ, barBRObj R V F (q + 1) ⟶ barBRObj R V F q := barBRDiffGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (exteriorPower.map 2 φ)
theorem barBRDiff_comp (φ : F →ₗ[R] V) [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] (q : ℕ) : barBRDiff φ (q + 1) ≫ barBRDiff φ q = 0 := barBRDiffGen_comp (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (exteriorPower.map 2 φ) (extAct_zero_comp_zero φ) (extAct_comp_eq_zero_of_three_le φ) (exteriorPower_map_two_comp_extAct φ) q
/-- The **bar-expanded Buchsbaum–Rim chain complex** `R(det(φ))` (`BS2` §7.5, L745–753; Buchsbaum–Rim 1964 §1 p. 200). -/
noncomputable def barBRComplex (φ : F →ₗ[R] V) [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] : ChainComplex (ModuleCat.{u} R) ℕ := ChainComplex.of (barBRObj R V F) (barBRDiff φ) (barBRDiff_comp φ)
private lemma le_barWeight2 : ∀ {n : ℕ} (s : Fin n → Fin 2), n + 2 ≤ barWeight2 s
  | 0, _ => le_rfl
  | n + 1, s => by have ih := le_barWeight2 (Fin.init s); change n + 3 ≤ barWeight2 (Fin.init s) + ((s (Fin.last _)).val + 1); omega
/-- When `F = Fin m → R`, `barBRComplex φ` vanishes in all degrees `q ≥ m` (`q ≥ 1`). -/
theorem barBRComplex_X_subsingleton {m : ℕ} (φ : (Fin m → R) →ₗ[R] V) [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] {q : ℕ} (hq1 : 1 ≤ q) (hqm : m ≤ q) : Subsingleton ((barBRComplex φ).X q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq1; change Subsingleton (∀ s : Fin n → Fin 2, barWordMod R V n s ⊗[R] ⋀[R]^(barWeight2 s) (Fin m → R))
  have hempty : IsEmpty (Set.powersetCard (Fin m) (m + 1)) := ⟨fun p => by
    have hle := Finset.card_le_univ p.1; rw [p.2, Fintype.card_fin] at hle; omega⟩
  have hsub0 : Subsingleton (⋀[R]^(m + 1) (Fin m → R)) := ⟨fun x y => ((Pi.basisFun R (Fin m)).exteriorPower (m + 1)).repr.injective (Finsupp.ext fun i => (hempty.false i).elim)⟩
  have : ∀ s : Fin n → Fin 2, Subsingleton (barWordMod R V n s ⊗[R] ⋀[R]^(barWeight2 s) (Fin m → R)) := fun s => by
    have hsub : Subsingleton (⋀[R]^(barWeight2 s) (Fin m → R)) := subsingleton_exteriorPower_of_le (k := m + 1) (by have := le_barWeight2 s; omega); refine ⟨fun a b => ?_⟩
    have hz : ∀ z : barWordMod R V n s ⊗[R] ⋀[R]^(barWeight2 s) (Fin m → R), z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul u v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (hz a).trans (hz b).symm
  exact Pi.instSubsingleton
/-- For `V = Fin 2 → R`, zeroth homology of `barBRComplex φ` is `R ⧸ minorsIdeal2 φ`. -/
theorem barBRComplex_homologyZeroEquiv (φ : F →ₗ[R] (Fin 2 → R)) : Nonempty (((barBRComplex φ).homology 0) ≃ₗ[R] R ⧸ minorsIdeal2 φ) := by
  let C := barBRComplex φ; let sc0 := C.sc' 1 0 0; have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  let iso0 : C.homology 0 ≅ ModuleCat.of R (⋀[R]^2 (Fin 2 → R) ⧸ LinearMap.range (sc0.f.hom)) := C.isoHomologyι₀ ≪≫ C.opcyclesIsoSc' 1 0 0 hprev (by simp) ≪≫
      sc0.moduleCatOpcyclesIso
  let e : ⋀[R]^2 (Fin 2 → R) ≃ₗ[R] R := (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv
  have hdet (u v : F) : e (exteriorPower.map 2 φ (exteriorPower.ιMulti R 2 ![u, v])) = φ u 0 * φ v 1 - φ v 0 * φ u 1 := by
    have hcomp : φ ∘ ![u, v] = ![φ u, φ v] := funext fun i => by fin_cases i <;> rfl
    rw [exteriorPower.map_apply_ιMulti, hcomp]; dsimp only [e]; rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply, Matrix.det_fin_two]; simp; ring
  have hmem (z : ⋀[R]^2 F) : e (exteriorPower.map 2 φ z) ∈ minorsIdeal2 φ := by
    have hx : z ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2)) := by (rw [exteriorPower.ιMulti_span]; trivial)
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨v, rfl⟩ := hy; exact Ideal.subset_span ⟨v 0, v 1, by
        have hv : ![v 0, v 1] = v := funext fun i => by fin_cases i <;> rfl
        simpa [hv] using hdet (v 0) (v 1)⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, map_add]; exact Ideal.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  let e' : sc0.X₂ ≃ₗ[R] R := e
  have hmap : Submodule.map e'.toLinearMap (LinearMap.range (sc0.f.hom)) = minorsIdeal2 φ := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact hmem ((TensorProduct.lid R (⋀[R]^2 F)) (x Fin.elim0))
    · rw [minorsIdeal2, Ideal.span_le]; rintro _ ⟨u, v, rfl⟩; refine ⟨exteriorPower.map 2 φ (exteriorPower.ιMulti R 2 ![u, v]), ⟨fun _ => (1 : R) ⊗ₜ[R] exteriorPower.ιMulti R 2 ![u, v], ?_⟩, hdet u v⟩; change exteriorPower.map 2 φ ((TensorProduct.lid R (⋀[R]^2 F)) ((1 : R) ⊗ₜ[R] _)) = _; simp
  exact ⟨iso0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ e' hmap)⟩
end BarBRComplex
end Lib.General.Algebra.Determinantal
