module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import Lib.General.Algebra.Determinantal.UniversalAcyclicity
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Base Change and Semilinear Naturality under Ring Homomorphisms (Finding F-7)

Full functoriality and base-change naturality of the Eagon–Northcott and bar-expanded
Buchsbaum–Rim complexes under ring homomorphisms (`ROUTE.lock.md` Finding F-7; `BS2` §7.5–§7.6):
* Arbitrary ring homomorphisms `f : R →+* S`: `eagonNorthcottBaseChangeIso`,
  `barBRComplexBaseChangeIso`, `genericBarBRComplex_specialization_iso`, and flat base-change
  acyclicity (`barBRComplex_exactAt_of_flat_baseChange`, `genericBarBRComplex_exactAt_of_flat`).
* Semilinear naturality (`B`-action on `R_poly`): `barBRComplexSemilinearMap` commuting with
  differentials, respecting `id` and `comp`, and preserving `exteriorPowerDistinct`.
-/

@[expose] public section
open CategoryTheory
open scoped TensorProduct
namespace Lib.General.Algebra.Determinantal
universe u
section SemilinearPrimitives
variable {R S : Type u} [CommRing R] [CommRing S]
/-- Semilinear tensor product of two `σ`-semilinear maps `A →ₛₗ[σ] A'` and `B →ₛₗ[σ] B'`. -/
noncomputable def tensorSemilinearMap (σ : R →+* S)
    {A B A' B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module S A'] [AddCommGroup B'] [Module S B']
    (f₁ : A →ₛₗ[σ] A') (f₂ : B →ₛₗ[σ] B') : A ⊗[R] B →ₛₗ[σ] A' ⊗[S] B' :=
  letI : Module R (A' ⊗[S] B') := Module.compHom (A' ⊗[S] B') σ
  let l := TensorProduct.lift <| LinearMap.mk₂ R (fun a b => f₁ a ⊗ₜ[S] f₂ b)
    (fun _ _ _ => by rw [map_add, TensorProduct.add_tmul])
    (fun r a b => by change f₁ (r • a) ⊗ₜ[S] f₂ b = σ r • (f₁ a ⊗ₜ[S] f₂ b); rw [map_smulₛₗ, TensorProduct.smul_tmul'])
    (fun _ _ _ => by rw [map_add, TensorProduct.tmul_add])
    (fun r a b => by change f₁ a ⊗ₜ[S] f₂ (r • b) = σ r • (f₁ a ⊗ₜ[S] f₂ b); rw [map_smulₛₗ, TensorProduct.tmul_smul])
  { toFun := l, map_add' := l.map_add', map_smul' := fun r x => l.map_smul' r x }
/-- Semilinear functoriality of `k`-th exterior power along `σ : R →+* S` and `g : M →ₛₗ[σ] M'`. -/
noncomputable def exteriorPowerSemilinearMap (σ : R →+* S)
    {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
    (g : M →ₛₗ[σ] M') (k : ℕ) : ⋀[R]^k M →ₛₗ[σ] ⋀[S]^k M' :=
  letI : Algebra R S := σ.toAlgebra
  letI : Module R M' := Module.compHom M' σ
  let gBaseR : S ⊗[R] M →ₗ[R] M' := TensorProduct.lift <| LinearMap.mk₂ R (fun s m => s • g m)
    (fun _ _ _ => add_smul _ _ _)
    (fun r s m => by change (σ r * s) • g m = σ r • (s • g m); rw [mul_smul])
    (fun _ _ _ => by rw [map_add, smul_add])
    (fun r s m => by change s • g (r • m) = σ r • (s • g m); rw [map_smulₛₗ, smul_comm])
  let gBase : S ⊗[R] M →ₗ[S] M' :=
    { toFun := gBaseR, map_add' := gBaseR.map_add'
      map_smul' := fun s x => by
        induction x using TensorProduct.inductionOn with
        | tmul s' m => change gBaseR ((s * s') ⊗ₜ[R] m) = s • gBaseR (s' ⊗ₜ[R] m); simp [gBaseR, mul_smul]
        | add _ _ ha hb => simp [smul_add, ha, hb] }
  let step1 : ⋀[R]^k M →ₛₗ[σ] S ⊗[R] ⋀[R]^k M :=
    { toFun := fun x => (1 : S) ⊗ₜ[R] x, map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
      map_smul' := fun r x => by
        change (1 : S) ⊗ₜ[R] (r • x) = σ r • ((1 : S) ⊗ₜ[R] x)
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S r]; rfl }
  ((exteriorPower.map k gBase).comp
    (TauCeti.exteriorPower.equivBaseChange S k).symm.toLinearMap).comp step1
/-- Contragredient `σ`-semilinear map on duals induced by `gV : V ≃ₛₗ[σ] V'`. -/
noncomputable def dualSemilinearMap {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
    (gV : V ≃ₛₗ[σ] V') : Module.Dual R V →ₛₗ[σ] Module.Dual S V' where
  toFun u :=
    { toFun := fun w => σ (u (gV.symm w)), map_add' := fun _ _ => by simp
      map_smul' := fun s w => by
        simp only [LinearEquiv.map_smulₛₗ, map_smul, RingHom.id_apply, smul_eq_mul, map_mul,
          RingHomInvPair.comp_apply_eq₂] }
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp
/-- Semilinear map on `barWordMod` induced by `gV : V ≃ₛₗ[σ] V'`. -/
noncomputable def barWordSemilinearMap {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
    (gV : V ≃ₛₗ[σ] V') :
    ∀ (n : ℕ) (s : Fin n → Fin 2), barWordMod R V n s →ₛₗ[σ] barWordMod S V' n s
  | 0, _ =>
      { toFun := fun (x : R) => (σ x : S), map_add' := fun (x y : R) => map_add σ x y
        map_smul' := fun r (x : R) => by change σ (r * x) = σ r * σ x; exact map_mul σ r x }
  | n + 1, s =>
      tensorSemilinearMap σ (barWordSemilinearMap gV n (Fin.init s))
        (exteriorPowerSemilinearMap σ (dualSemilinearMap gV) ((s (Fin.last n)).val + 1))
end SemilinearPrimitives
section PrivateEngine
variable {R S : Type u} [CommRing R] [CommRing S]
private theorem extSL_ext {σ : R →+* S} {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {k : ℕ} (f₁ f₂ : ⋀[R]^k M →ₛₗ[σ] N) (h : ∀ v : Fin k → M, f₁ (exteriorPower.ιMulti R k v) = f₂ (exteriorPower.ιMulti R k v)) : f₁ = f₂ :=
  LinearMap.ext fun x => Submodule.span_induction (fun _ ⟨v, hv⟩ => hv ▸ h v) (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun r _ _ hx => by simp [map_smulₛₗ, hx]) (exteriorPower.mem_span_ιMulti x)
private theorem bw_ind' {V : Type u} [AddCommGroup V] [Module R V] {n : ℕ} {s : Fin (n + 1) → Fin 2} {P : barWordMod R V (n + 1) s → Prop} (hadd : ∀ x y, P x → P y → P (x + y)) (ht : ∀ (a : barWordMod R V n (Fin.init s)) (b : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)), P (a ⊗ₜ[R] b)) : ∀ w : barWordMod R V (n + 1) s, P w := fun w => by dsimp only [barWordMod] at w; induction w using TensorProduct.inductionOn with | tmul a b => exact ht a b | add _ _ h1 h2 => exact hadd _ _ h1 h2
private theorem tensorSL_tmul {σ : R →+* S} {A B A' B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup A'] [Module S A'] [AddCommGroup B'] [Module S B'] (f₁ : A →ₛₗ[σ] A') (f₂ : B →ₛₗ[σ] B') (a : A) (b : B) : tensorSemilinearMap σ f₁ f₂ (a ⊗ₜ[R] b) = f₁ a ⊗ₜ[S] f₂ b := by
  simp only [tensorSemilinearMap, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
private theorem extSL_ιMulti {σ : R →+* S} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] (g : M →ₛₗ[σ] M') (k : ℕ) (v : Fin k → M) : exteriorPowerSemilinearMap σ g k (exteriorPower.ιMulti R k v) = exteriorPower.ιMulti S k (g ∘ v) := by
  let : Algebra R S := σ.toAlgebra; dsimp only [exteriorPowerSemilinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti]; congr 1; funext i; simp [LinearMap.mk₂_apply]
private theorem extSL_wedge11 {σ : R →+* S} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] (g : M →ₛₗ[σ] M') (α β : ⋀[R]^1 M) : exteriorPowerSemilinearMap σ g 2 (wedge11 M α β) = wedge11 M' (exteriorPowerSemilinearMap σ g 1 α) (exteriorPowerSemilinearMap σ g 1 β) := by
  obtain ⟨u, rfl⟩ := (exteriorPower.oneEquiv R M).symm.surjective α; obtain ⟨v, rfl⟩ := (exteriorPower.oneEquiv R M).symm.surjective β
  have h1 : ∀ w : M, (exteriorPower.oneEquiv R M).symm w = exteriorPower.ιMulti R 1 ![w] := fun w => (exteriorPower.oneEquiv R M).injective (by simp [exteriorPower.oneEquiv_ιMulti])
  have hg1 : ∀ w : M, (g ∘ ![w]) = ![g w] := fun w => funext fun i => by fin_cases i; rfl
  have hg2 : (g ∘ ![u, v]) = ![g u, g v] := funext fun i => by fin_cases i <;> rfl
  rw [h1 u, h1 v, extSL_ιMulti]; simp [wedge11, LinearMap.mk₂_apply, exteriorPower.oneEquiv_ιMulti, hg1, extSL_ιMulti, hg2]
private theorem extSL_zeroEquiv {σ : R →+* S} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] (g : M →ₛₗ[σ] M') (x : ⋀[R]^0 M) : σ (exteriorPower.zeroEquiv R M x) = exteriorPower.zeroEquiv S M' (exteriorPowerSemilinearMap σ g 0 x) :=
  Submodule.span_induction (fun _ ⟨v, hv⟩ => by simp [← hv, extSL_ιMulti, exteriorPower.zeroEquiv_ιMulti]) (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun r _ _ hx => by simp [map_smulₛₗ, hx]) (exteriorPower.mem_span_ιMulti x)
private theorem extSL_koszul {σ : R →+* S} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] (g : M →ₛₗ[σ] M') (u : Module.Dual R M) (u' : Module.Dual S M') (hu : ∀ m, σ (u m) = u' (g m)) (k : ℕ) (x : ⋀[R]^(k + 1) M) : exteriorPowerSemilinearMap σ g k (TauCeti.koszulDifferential u k x) = TauCeti.koszulDifferential u' k (exteriorPowerSemilinearMap σ g (k + 1) x) :=
  LinearMap.congr_fun (extSL_ext ((exteriorPowerSemilinearMap σ g k).comp (TauCeti.koszulDifferential u k)) ((TauCeti.koszulDifferential u' k).comp (exteriorPowerSemilinearMap σ g (k + 1))) fun v => by
    simp only [LinearMap.comp_apply, TauCeti.koszulDifferential_ιMulti, extSL_ιMulti, map_sum, map_smulₛₗ, map_mul, map_pow, map_neg, map_one, hu]; rfl) x
private theorem extSL_extAct {σ : R →+* S} {F F' V V' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gF : F →ₛₗ[σ] F') (gV : V →ₛₗ[σ] V') (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') (φ : F →ₗ[R] V) (φ' : F' →ₗ[S] V') (hφ : ∀ x, gV (φ x) = φ' (gF x)) (hdual : ∀ u v, gVdual u (gV v) = σ (u v)) (s : Fin 2) (k : ℕ) (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (y : ⋀[R]^(k + (s.val + 1)) F) : exteriorPowerSemilinearMap σ gF k (extAct φ s k α y) = extAct φ' s k (exteriorPowerSemilinearMap σ gVdual (s.val + 1) α) (exteriorPowerSemilinearMap σ gF (k + (s.val + 1)) y) := by
  have hdu : ∀ (u : Module.Dual R V) (x : F), σ ((φ.dualMap u) x) = (φ'.dualMap (gVdual u)) (gF x) := fun u x => by simp [← hφ x, hdual u (φ x)]
  rcases s with ⟨_ | _ | _, hs⟩
  · obtain ⟨u, rfl⟩ := (exteriorPower.oneEquiv R (Module.Dual R V)).symm.surjective α
    have h1 : (exteriorPower.oneEquiv R (Module.Dual R V)).symm u = exteriorPower.ιMulti R 1 ![u] := (exteriorPower.oneEquiv R _).injective (by simp [exteriorPower.oneEquiv_ιMulti])
    have hg1 : (gVdual ∘ ![u]) = ![gVdual u] := funext fun i => by fin_cases i; rfl
    change exteriorPowerSemilinearMap σ gF k (extAct φ 0 k _ y) = extAct φ' 0 k (exteriorPowerSemilinearMap σ gVdual 1 _) (exteriorPowerSemilinearMap σ gF (k + 1) y)
    rw [h1, extSL_ιMulti, hg1]; dsimp only [extAct, contractLeft1ₗ]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]; exact extSL_koszul gF _ _ (hdu u) k y
  · refine Submodule.span_induction (fun _ ⟨v, hv⟩ => ?_) (by simp) (fun _ _ _ _ h1 h2 => by simp only [map_add, LinearMap.add_apply]; rw [h1, h2]) (fun r _ _ h1 => by simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply]; rw [h1]) (exteriorPower.mem_span_ιMulti α)
    have hv' : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    have hg2 : (gVdual ∘ ![v 0, v 1]) = ![gVdual (v 0), gVdual (v 1)] := funext fun i => by fin_cases i <;> rfl
    have hm : ∀ {T : Type u} [CommRing T] {A B : Type u} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] (ψ : A →ₗ[T] B) (u₀ u₁ : A),
        exteriorPower.map 2 ψ (exteriorPower.ιMulti T 2 ![u₀, u₁]) = exteriorPower.ιMulti T 2 ![ψ u₀, ψ u₁] := fun ψ u₀ u₁ => by rw [exteriorPower.map_apply_ιMulti]; congr 1; ext i; fin_cases i <;> rfl
    change exteriorPowerSemilinearMap σ gF k (extAct φ 1 k _ y) = extAct φ' 1 k (exteriorPowerSemilinearMap σ gVdual 2 _) (exteriorPowerSemilinearMap σ gF (k + 2) y)
    rw [← hv, hv', extSL_ιMulti, hg2]; dsimp only [extAct]; simp only [LinearMap.comp_apply, hm, contractLeft2_ιMulti]; rw [extSL_koszul gF _ _ (hdu (v 0)) k, extSL_koszul gF _ _ (hdu (v 1)) (k + 1)]
  · omega
private noncomputable def bwCast {V : Type u} [AddCommGroup V] [Module R V] {k : ℕ} {s₁ s₂ : Fin k → Fin 2} (h : s₁ = s₂) : barWordMod R V k s₁ →ₗ[R] barWordMod R V k s₂ := h ▸ LinearMap.id
private noncomputable def bwSL {σ : R →+* S} {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') : ∀ (n : ℕ) (s : Fin n → Fin 2), barWordMod R V n s →ₛₗ[σ] barWordMod S V' n s
  | 0, _ => { toFun := fun (x : R) => (σ x : S), map_add' := map_add σ, map_smul' := fun r (x : R) => by change σ (r * x) = σ r * σ x; exact map_mul σ r x }
  | n + 1, s => tensorSemilinearMap σ (bwSL gVdual n (Fin.init s)) (exteriorPowerSemilinearMap σ gVdual ((s (Fin.last n)).val + 1))
private theorem bwSL_tmul {σ : R →+* S} {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') {n : ℕ} {s : Fin (n + 1) → Fin 2} (a : barWordMod R V n (Fin.init s)) (b : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) : bwSL gVdual (n + 1) s (a ⊗ₜ[R] b) = bwSL gVdual n (Fin.init s) a ⊗ₜ[S] exteriorPowerSemilinearMap σ gVdual _ b := tensorSL_tmul _ _ a b
private noncomputable def barBRSL {σ : R →+* S} {F F' V V' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gF : F →ₛₗ[σ] F') (gV : V →ₛₗ[σ] V') (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') : ∀ q : ℕ, barBRObj R V F q →ₛₗ[σ] barBRObj S V' F' q
  | 0 => exteriorPowerSemilinearMap σ gV 2
  | n + 1 => { toFun := fun x s => tensorSemilinearMap σ (bwSL gVdual n s) (exteriorPowerSemilinearMap σ gF (barWeight2 s)) (x s), map_add' := fun _ _ => funext fun _ => by simp, map_smul' := fun _ _ => funext fun _ => by simp }
private theorem bwDiffSucc_tmul {V : Type u} [AddCommGroup V] [Module R V] {n : ℕ} (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) (a : barWordMod R V (n + 2) (Fin.init s)) (β : ⋀[R]^((s (Fin.last (n + 2))).val + 1) (Module.Dual R V)) : barWordDiffComp R V (n + 1) s t (a ⊗ₜ[R] β) = (if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then (barWordDiffComp R V n (Fin.init s) (Fin.init t) a ⊗ₜ[R] extCast (by rw [hlast]) β : barWordMod R V (n + 2) t) else 0) + (if htail : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then ((-1 : R) ^ (n + 2)) • ((TensorProduct.map (bwCast htail.1) (extCast (by simp [htail.2.2.2]))).comp <| (TensorProduct.map LinearMap.id (TensorProduct.lift (wedge11 (Module.Dual R V)))).comp <| (TensorProduct.assoc R _ _ _).toLinearMap.comp <| TensorProduct.map (TensorProduct.map LinearMap.id (extCast (by simp [Fin.init_def, htail.2.1]))) (extCast (by simp [htail.2.2.1]))) (a ⊗ₜ[R] β) else 0) := by
  dsimp only [barWordDiffComp]; erw [LinearMap.add_apply]; congr 1
  · by_cases hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1))
    · erw [dite_eq_left_of_eq_true (eq_true hlast), dite_eq_left_of_eq_true (eq_true hlast), TensorProduct.map_tmul]
    · erw [dite_eq_right_of_eq_false (eq_false hlast), dite_eq_right_of_eq_false (eq_false hlast), LinearMap.zero_apply]; rfl
  · by_cases htail : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1
    · erw [dite_eq_left_of_eq_true (eq_true htail), dite_eq_left_of_eq_true (eq_true htail)]; rfl
    · erw [dite_eq_right_of_eq_false (eq_false htail), dite_eq_right_of_eq_false (eq_false htail), LinearMap.zero_apply]; rfl
private theorem bwDiffTail_tmul {V : Type u} [AddCommGroup V] [Module R V] {n : ℕ} (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) (ht : Fin.init (Fin.init s) = Fin.init t ∧ s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1) (a₀ : barWordMod R V (n + 1) (Fin.init (Fin.init s))) (α : ⋀[R]^((Fin.init s (Fin.last (n + 1))).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last (n + 2))).val + 1) (Module.Dual R V)) : ((TensorProduct.map (bwCast ht.1) (extCast (by simp [ht.2.2.2]))).comp <| (TensorProduct.map LinearMap.id (TensorProduct.lift (wedge11 (Module.Dual R V)))).comp <| (TensorProduct.assoc R _ _ _).toLinearMap.comp <| TensorProduct.map (TensorProduct.map LinearMap.id (extCast (by simp [Fin.init_def, ht.2.1]))) (extCast (by simp [ht.2.2.1]))) ((a₀ ⊗ₜ[R] α : barWordMod R V (n + 2) (Fin.init s)) ⊗ₜ[R] β) = (bwCast ht.1 a₀ ⊗ₜ[R] extCast (by simp [ht.2.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [Fin.init_def, ht.2.1]) α) (extCast (by simp [ht.2.2.1]) β)) : barWordMod R V (n + 2) t) := rfl
private theorem hcastE_sl {σ : R →+* S} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] (g : M →ₛₗ[σ] M') {a b : ℕ} (h : a = b) (x : ⋀[R]^a M) : exteriorPowerSemilinearMap σ g b (extCast h x) = extCast h (exteriorPowerSemilinearMap σ g a x) := by subst h; rfl
private theorem bwSL_bwCast {σ : R →+* S} {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') {k : ℕ} {s₁ s₂ : Fin k → Fin 2} (h : s₁ = s₂) (x : barWordMod R V k s₁) : bwSL gVdual k s₂ (bwCast h x) = bwCast h (bwSL gVdual k s₁ x) := by subst h; rfl
private theorem bwDiffZero_tmul {V : Type u} [AddCommGroup V] [Module R V] (s : Fin 2 → Fin 2) (t : Fin 1 → Fin 2) (h : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1) (r : barWordMod R V 0 (Fin.init (Fin.init s))) (α : ⋀[R]^((Fin.init s (Fin.last 0)).val + 1) (Module.Dual R V)) (β : ⋀[R]^((s (Fin.last 1)).val + 1) (Module.Dual R V)) : barWordDiffComp R V 0 s t ((r ⊗ₜ[R] α : barWordMod R V 1 (Fin.init s)) ⊗ₜ[R] β) = (-1 : R) • (r ⊗ₜ[R] extCast (by simp [h.2.2]) (wedge11 (Module.Dual R V) (extCast (by simp [Fin.init_def, h.1]) α) (extCast (by simp [h.2.1]) β))) := by
  dsimp only [barWordDiffComp]; rw [dite_eq_left h]; rfl
private theorem bwSL_comm_diff {σ : R →+* S} {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') : ∀ (n : ℕ) (s : Fin (n + 2) → Fin 2) (t : Fin (n + 1) → Fin 2) (w : barWordMod R V (n + 2) s), bwSL gVdual (n + 1) t (barWordDiffComp R V n s t w) = barWordDiffComp S V' n s t (bwSL gVdual (n + 2) s w)
  | 0, s, t, w => by
    revert w; refine bw_ind' (fun _ _ h1 h2 => by simp only [map_add] at h1 h2 ⊢; rw [h1, h2]) fun a β => by
      revert a; refine bw_ind' (fun _ _ h1 h2 => by erw [TensorProduct.add_tmul, LinearMap.map_add, LinearMap.map_add, h1, h2]; erw [LinearMap.map_add]; rw [map_add]) fun r α => by
        by_cases h0 : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1
        · have hS1 := bwSL_tmul gVdual (s := s) (r ⊗ₜ[R] α : barWordMod R V 1 (Fin.init s)) β; have hS0 := bwSL_tmul gVdual (s := Fin.init s) r α
          rw [bwDiffZero_tmul s t h0 r α β, hS1, hS0]; erw [bwDiffZero_tmul s t h0, map_smulₛₗ, map_neg, map_one, bwSL_tmul]; rw [hcastE_sl, extSL_wedge11, hcastE_sl, hcastE_sl]; rfl
        · dsimp only [barWordDiffComp]; rw [dite_eq_right h0, dite_eq_right h0]; erw [LinearMap.zero_apply]
  | n + 1, s, t, w => by
    revert w; refine bw_ind' (fun _ _ h1 h2 => by simp only [map_add] at h1 h2 ⊢; rw [h1, h2]) fun a β => by
      have hbw := bwSL_tmul gVdual (s := s) a β; erw [bwDiffSucc_tmul]; erw [map_add]; rw [hbw]; erw [bwDiffSucc_tmul]; congr 1
      · split_ifs with hlast
        · erw [bwSL_tmul]; rw [bwSL_comm_diff gVdual n, hcastE_sl]
        · erw [map_zero]; rfl
      · split_ifs with hinit
        · clear hbw; revert a; refine bw_ind' (fun _ _ h1 h2 => by erw [TensorProduct.add_tmul, LinearMap.map_add, smul_add, map_add, LinearMap.map_add, TensorProduct.add_tmul, LinearMap.map_add, smul_add, h1, h2]; rfl) fun a₀ α => by
            erw [map_smulₛₗ, map_pow, map_neg, map_one]; refine congrArg _ ?_
            have hL := bwDiffTail_tmul s t hinit a₀ α β; have hR := bwDiffTail_tmul s t hinit (bwSL gVdual (n + 1) _ a₀) (exteriorPowerSemilinearMap σ gVdual _ α) (exteriorPowerSemilinearMap σ gVdual _ β)
            have hS0 := bwSL_tmul gVdual (s := Fin.init s) a₀ α
            rw [hL]; erw [hS0, hR, bwSL_tmul gVdual (s := t) _ _]; rw [bwSL_bwCast, hcastE_sl, extSL_wedge11, hcastE_sl, hcastE_sl]
        · erw [map_zero]; rfl
private theorem barBRRight_tmul {F V : Type u} [AddCommGroup F] [Module R F] [AddCommGroup V] [Module R V] (φ : F →ₗ[R] V) (n : ℕ) (s : Fin (n + 1) → Fin 2) (a₀ : barWordMod R V n (Fin.init s)) (α : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) (y : ⋀[R]^(barWeight2 s) F) : barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) n s (((a₀ ⊗ₜ[R] α : barWordMod R V (n + 1) s) ⊗ₜ[R] y)) = (-1 : R) ^ (n + 1) • (a₀ ⊗ₜ[R] extAct φ (s (Fin.last n)) (barWeight2 (Fin.init s)) α y) := rfl
private theorem barBRSL_comm_d {σ : R →+* S} {F F' V V' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gF : F →ₛₗ[σ] F') (gV : V →ₛₗ[σ] V') (gVdual : Module.Dual R V →ₛₗ[σ] Module.Dual S V') (φ : F →ₗ[R] V) (φ' : F' →ₗ[S] V') (hφ : ∀ x, gV (φ x) = φ' (gF x)) (hdual : ∀ u v, gVdual u (gV v) = σ (u v)) (q : ℕ) (x : barBRObj R V F (q + 1)) : barBRSL gF gV gVdual q ((barBRDiff φ q).hom x) = (barBRDiff φ' q).hom (barBRSL gF gV gVdual (q + 1) x) := by
  have hright : ∀ n (s : Fin (n + 1) → Fin 2) (z : barWordMod R V (n + 1) s ⊗[R] ⋀[R]^(barWeight2 s) F),
      tensorSemilinearMap σ (bwSL gVdual n (Fin.init s)) (exteriorPowerSemilinearMap σ gF _) (barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) n s z) =
        barBRRightMapGen (fun k => ModuleCat.of S (⋀[S]^k F')) (extAct φ') n s (tensorSemilinearMap σ (bwSL gVdual (n + 1) s) (exteriorPowerSemilinearMap σ gF (barWeight2 s)) z) := by
    intro n s z; induction z using TensorProduct.inductionOn with
    | add _ _ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | tmul a y =>
      revert a; refine bw_ind' (fun _ _ h1 h2 => by rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h1, h2]) fun a₀ α => by
        have hbw := bwSL_tmul gVdual (s := s) a₀ α; rw [barBRRight_tmul, map_smulₛₗ, map_pow, map_neg, map_one, tensorSL_tmul]; erw [tensorSL_tmul, hbw, barBRRight_tmul, extSL_extAct gF gV gVdual φ φ' hφ hdual]; rfl
  match q with
  | 0 =>
    let z : R ⊗[R] ⋀[R]^2 F := x Fin.elim0
    let T : R ⊗[R] ⋀[R]^2 F →ₛₗ[σ] S ⊗[S] ⋀[S]^2 F' := tensorSemilinearMap σ (bwSL gVdual 0 Fin.elim0) (exteriorPowerSemilinearMap σ gF 2)
    change barBRSL gF gV gVdual 0 (exteriorPower.map 2 φ (TensorProduct.lid R (⋀[R]^2 F) z)) = exteriorPower.map 2 φ' (TensorProduct.lid S (⋀[S]^2 F') (T z))
    induction z using TensorProduct.inductionOn with
    | add _ _ h1 h2 => rw [map_add T]; simp only [map_add, h1, h2]
    | tmul r y =>
      have htm : T (r ⊗ₜ[R] y) = (σ r : S) ⊗ₜ[S] exteriorPowerSemilinearMap σ gF 2 y := tensorSL_tmul _ _ r y
      rw [htm, TensorProduct.lid_tmul, TensorProduct.lid_tmul]; dsimp only [barBRSL]; rw [map_smul, map_smulₛₗ, map_smul]; refine congrArg ((σ r : S) • ·) ?_
      exact LinearMap.congr_fun (extSL_ext ((exteriorPowerSemilinearMap σ gV 2).comp (exteriorPower.map 2 φ)) ((exteriorPower.map 2 φ').comp (exteriorPowerSemilinearMap σ gF 2)) fun v => by
        simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, extSL_ιMulti]; congr 1; funext i; exact hφ (v i)) y
  | 1 =>
    funext t; simp only [barBRSL, barBRDiff, barBRDiffGen, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_; cases Subsingleton.elim (Fin.init s) t; exact hright 0 s (x s)
  | n + 2 =>
    funext t; have hcastF : ∀ {a b} (h : a = b) (y : ⋀[R]^a F), exteriorPowerSemilinearMap σ gF b ((show ⋀[R]^a F →ₗ[R] ⋀[R]^b F from h ▸ LinearMap.id) y) = (show ⋀[S]^a F' →ₗ[S] ⋀[S]^b F' from h ▸ LinearMap.id) (exteriorPowerSemilinearMap σ gF a y) := by rintro _ _ rfl _; rfl
    simp only [barBRSL, barBRDiff, barBRDiffGen, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]; congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    · split_ifs with hw
      · simp only [LinearMap.comp_apply, LinearMap.proj_apply]; generalize x s = z; induction z using TensorProduct.inductionOn with
        | add _ _ h1 h2 => simp only [map_add, h1, h2] | tmul w y => simp only [TensorProduct.map_tmul, tensorSL_tmul, bwSL_comm_diff gVdual n s t w, hcastF hw]
      · simp only [LinearMap.zero_apply, map_zero]
    · split_ifs with hi
      · simp only [LinearMap.comp_apply, LinearMap.proj_apply]; subst hi; exact hright (n + 1) s (x s)
      · simp only [LinearMap.zero_apply, map_zero]
end PrivateEngine
section BaseChange
/-- Extension of scalars of an `ℕ`-indexed chain complex along `f : R →+* S`. -/
noncomputable def baseChangeComplex {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (C : ChainComplex (ModuleCat.{u} R) ℕ) : ChainComplex (ModuleCat.{u} S) ℕ :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).obj C
/-- Universal specialization `ℤ[X_{2 × m}] →+* S` evaluating at `M : Matrix (Fin 2) (Fin m) S`. -/
noncomputable def matrixEvalHom {S : Type u} [CommRing S] {m : ℕ} (M : Matrix (Fin 2) (Fin m) S) : TwoByMMatrixPoly ℤ m →+* S :=
  MvPolynomial.eval₂Hom (Int.castRingHom S) fun p : Fin 2 × Fin m => M p.1 p.2
section BaseChangeHelpers
private noncomputable def extendScalarsIso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) (M : ModuleCat.{u} R) : (ModuleCat.extendScalars f).obj M ≅ ModuleCat.of S (S ⊗[R] M) := by
  subst hf; let E := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S); letI : IsScalarTower R S E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl; exact LinearEquiv.toModuleIso (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S : E ≃ₗ[S] S) (LinearEquiv.refl R M))
private theorem extendScalarsIso_naturality {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) {M N : ModuleCat.{u} R} (g : M ⟶ N) : (ModuleCat.extendScalars f).map g ≫ (extendScalarsIso f hf N).hom = (extendScalarsIso f hf M).hom ≫ ModuleCat.ofHom (g.hom.baseChange S) := by subst hf; exact ModuleCat.ExtendScalars.hom_ext fun _ => rfl
private theorem chainComplexBaseChangeIso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) (X : ℕ → ModuleCat.{u} R) (dX : ∀ n, X (n + 1) ⟶ X n) (hX : ∀ n, dX (n + 1) ≫ dX n = 0) (Y : ℕ → ModuleCat.{u} S) (dY : ∀ n, Y (n + 1) ⟶ Y n) (hY : ∀ n, dY (n + 1) ≫ dY n = 0) (e : ∀ q, (S ⊗[R] X q) ≃ₗ[S] Y q) (hd : ∀ q (x : X (q + 1)), e q ((1 : S) ⊗ₜ[R] (dX q).hom x) = (dY q).hom (e (q + 1) ((1 : S) ⊗ₜ[R] x))) : Nonempty (baseChangeComplex f (ChainComplex.of X dX hX) ≅ ChainComplex.of Y dY hY) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun q => extendScalarsIso f hf (X q) ≪≫ (e q).toModuleIso) ?_⟩; rintro _ q rfl; simp only [baseChangeComplex, Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d, Iso.trans_hom, LinearEquiv.toModuleIso_hom, ← Category.assoc]
  rw [extendScalarsIso_naturality f hf (dX q), Category.assoc, Category.assoc]; congr 1; refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_); induction z using TensorProduct.inductionOn with
  | add _ _ h1 h2 => simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add] at h1 h2 ⊢; rw [h1, h2]
  | tmul s x => have h1 : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
                change (dY q).hom ((e (q + 1)) (s ⊗ₜ[R] x)) = (e q) ((dX q).hom.baseChange S (s ⊗ₜ[R] x)); rw [h1, map_smul, map_smul, map_smul, map_smul, LinearMap.baseChange_tmul, hd q x]
private noncomputable def bcPull {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B] (e : (S ⊗[R] A) ≃ₗ[S] B) : A →ₛₗ[f] B :=
  { toFun := fun a => e ((1 : S) ⊗ₜ[R] a), map_add' := fun _ _ => by rw [TensorProduct.tmul_add, map_add], map_smul' := fun r a => by change e ((1 : S) ⊗ₜ[R] (r • a)) = f r • e ((1 : S) ⊗ₜ[R] a); rw [TensorProduct.tmul_smul, ← hf, ← algebraMap_smul S r, map_smul] }
private def piSL {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (ι : Type) : (ι → R) →ₛₗ[f] (ι → S) :=
  { toFun := fun v i => f (v i), map_add' := fun _ _ => funext fun _ => map_add f _ _, map_smul' := fun r v => funext fun i => map_mul f r (v i) }
private noncomputable def extBCEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) : (S ⊗[R] ⋀[R]^k (ι → R)) ≃ₗ[S] ⋀[S]^k (ι → S) :=
  (TauCeti.exteriorPower.equivBaseChange S k).symm.trans ((TensorProduct.piScalarRight R S S ι).exteriorPower k)
private theorem extBCEquiv_eq {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) : bcPull f hf (extBCEquiv (R := R) (S := S) ι k) = exteriorPowerSemilinearMap f (piSL f ι) k := extSL_ext _ _ fun v => by
  subst hf; change (extBCEquiv (R := R) (S := S) ι k) ((1 : S) ⊗ₜ[R] exteriorPower.ιMulti R k v) = _; simp only [extBCEquiv, LinearEquiv.trans_apply, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul, LinearEquiv.exteriorPower_apply_ιMulti, extSL_ιMulti]; congr 1; funext i j; simp [piSL, Algebra.algebraMap_eq_smul_one]
private noncomputable def dualBCEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : (S ⊗[R] Module.Dual R (Fin 2 → R)) ≃ₗ[S] Module.Dual S (Fin 2 → S) := ((IsBaseChange.linearMap R S).finitePow (Fin 2)).toDualBaseChange
private noncomputable def bwBCEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : ∀ (n : ℕ) (s : Fin n → Fin 2), (S ⊗[R] barWordMod R (Fin 2 → R) n s) ≃ₗ[S] barWordMod S (Fin 2 → S) n s
  | 0, _ => TensorProduct.AlgebraTensorModule.rid R S S | n + 1, s => (TensorProduct.AlgebraTensorModule.distribBaseChange R S _ _).trans (TensorProduct.congr (bwBCEquiv R S n (Fin.init s)) ((TauCeti.exteriorPower.equivBaseChange S _).symm.trans ((dualBCEquiv R S).exteriorPower _)))
private noncomputable def barBRBCEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (m : ℕ) : ∀ q : ℕ, (S ⊗[R] barBRObj R (Fin 2 → R) (Fin m → R) q) ≃ₗ[S] barBRObj S (Fin 2 → S) (Fin m → S) q
  | 0 => extBCEquiv (R := R) (S := S) (Fin 2) 2 | n + 1 => (TensorProduct.piRight R S S _).trans (LinearEquiv.piCongrRight fun s => (TensorProduct.AlgebraTensorModule.distribBaseChange R S _ _).trans (TensorProduct.congr (bwBCEquiv R S n s) (extBCEquiv (R := R) (S := S) (Fin m) (barWeight2 s))))
private theorem bwBCEquiv_eq {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) : ∀ n s (w : barWordMod R (Fin 2 → R) n s), bwBCEquiv R S n s (1 ⊗ₜ[R] w) = bwSL (bcPull f hf (dualBCEquiv R S)) n s w
  | 0, _, w => by dsimp only [barWordMod] at w; subst hf; change w • (1 : S) = algebraMap R S w; rw [Algebra.smul_def, mul_one]
  | n + 1, s, w => by
    have hVd : ∀ k y, ((TauCeti.exteriorPower.equivBaseChange S k).symm.trans ((dualBCEquiv R S).exteriorPower k)) (1 ⊗ₜ[R] y) = exteriorPowerSemilinearMap f (bcPull f hf (dualBCEquiv R S)) k y := fun k y => LinearMap.congr_fun (extSL_ext (bcPull f hf ((TauCeti.exteriorPower.equivBaseChange S k).symm.trans ((dualBCEquiv R S).exteriorPower k))) (exteriorPowerSemilinearMap f (bcPull f hf (dualBCEquiv R S)) k) fun v => by change ((TauCeti.exteriorPower.equivBaseChange S k).symm.trans ((dualBCEquiv R S).exteriorPower k)) (1 ⊗ₜ[R] exteriorPower.ιMulti R k v) = _; simp [LinearEquiv.exteriorPower_apply_ιMulti, extSL_ιMulti]; rfl) y
    revert w; refine bw_ind' (fun _ _ h1 h2 => by erw [TensorProduct.tmul_add, map_add, map_add, h1, h2]) fun a b => by have hbw := bwSL_tmul (bcPull f hf (dualBCEquiv R S)) (s := s) a b; rw [hbw]; erw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, bwBCEquiv_eq f hf n (Fin.init s) a, hVd]
end BaseChangeHelpers
/-- Base change of `eagonNorthcottComplex` along any ring homomorphism `f : R →+* S`. -/
theorem eagonNorthcottBaseChangeIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (M : Matrix (Fin 2) (Fin m) R) :
    Nonempty (baseChangeComplex f (eagonNorthcottComplex (Matrix.toLin' M)) ≅
      eagonNorthcottComplex (Matrix.toLin' (M.map f))) := by
  let : Algebra R S := f.toAlgebra; let e : ∀ q, (S ⊗[R] eagonNorthcottObj R (Fin m → R) q) ≃ₗ[S] eagonNorthcottObj S (Fin m → S) q | 0 => TensorProduct.AlgebraTensorModule.rid R S S | n + 1 => (TensorProduct.piRight R S S _).trans (LinearEquiv.piCongrRight fun _ => extBCEquiv (R := R) (S := S) (Fin m) (n + 2))
  dsimp only [eagonNorthcottComplex]; refine chainComplexBaseChangeIso f rfl _ _ _ _ _ _ e fun q x => ?_
  have hc : ∀ (i : Fin 2) (v : Fin m → R), f ((Matrix.toLin' M v) i) = (Matrix.toLin' (M.map f) (piSL f (Fin m) v)) i := fun i v => by simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, piSL]
  have hex : ∀ k y, (extBCEquiv (R := R) (S := S) (Fin m) k) (1 ⊗ₜ[R] y) = exteriorPowerSemilinearMap f (piSL f (Fin m)) k y := fun k y => LinearMap.congr_fun (extBCEquiv_eq f rfl (Fin m) k) y
  cases q with
  | zero => dsimp only [e, eagonNorthcottDiff, eagonNorthcottObj] at x ⊢; simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one, hex]; change f _ = _; rw [extSL_zeroEquiv (piSL f (Fin m)), extSL_koszul (piSL f (Fin m)) (coord1 (Matrix.toLin' M)) (coord1 (Matrix.toLin' (M.map f))) (fun v => hc 1 v) 0, extSL_koszul (piSL f (Fin m)) (coord0 (Matrix.toLin' M)) (coord0 (Matrix.toLin' (M.map f))) (fun v => hc 0 v) 1]
  | succ n => funext a; dsimp only [e, eagonNorthcottDiff, eagonNorthcottObj] at x ⊢; simp only [ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.trans_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, map_add, hex]; congr 1; exact extSL_koszul (piSL f (Fin m)) (coord0 (Matrix.toLin' M)) (coord0 (Matrix.toLin' (M.map f))) (fun v => hc 0 v) (n + 2) _; exact extSL_koszul (piSL f (Fin m)) (coord1 (Matrix.toLin' M)) (coord1 (Matrix.toLin' (M.map f))) (fun v => hc 1 v) (n + 2) _
/-- Base change of `barBRComplex` along any ring homomorphism `f : R →+* S` (**Finding F-7**). -/
theorem barBRComplexBaseChangeIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (M : Matrix (Fin 2) (Fin m) R) :
    Nonempty (baseChangeComplex f (barBRComplex (Matrix.toLin' M)) ≅
      barBRComplex (Matrix.toLin' (M.map f))) := by
  let : Algebra R S := f.toAlgebra; dsimp only [barBRComplex]; refine chainComplexBaseChangeIso f rfl _ _ _ _ _ _ (barBRBCEquiv R S m) fun q x => ?_
  have hdual : ∀ u v, bcPull f rfl (dualBCEquiv R S) u (piSL f (Fin 2) v) = f (u v) := fun u v => by change ((IsBaseChange.linearMap R S).finitePow (Fin 2)).toDualBaseChange (1 ⊗ₜ[R] u) (((Algebra.linearMap R S).compLeft (Fin 2)) v) = f (u v); rw [IsBaseChange.toDualBaseChange_tmul, one_mul]; rfl
  have hbar : ∀ r y, barBRBCEquiv R S m r (1 ⊗ₜ[R] y) = barBRSL (piSL f (Fin m)) (piSL f (Fin 2)) (bcPull f rfl (dualBCEquiv R S)) r y
    | 0, y => LinearMap.congr_fun (extBCEquiv_eq f rfl (Fin 2) 2) y
    | n + 1, y => funext fun s => by simp only [barBRBCEquiv, barBRSL, LinearEquiv.trans_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, LinearMap.coe_mk, AddHom.coe_mk]; generalize y s = z; induction z using TensorProduct.inductionOn with | add _ _ h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2, map_add] | tmul a b => simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, tensorSL_tmul, bwBCEquiv_eq f rfl n s a]; congr 1; exact LinearMap.congr_fun (extBCEquiv_eq f rfl (Fin m) (barWeight2 s)) b
  have hφ : ∀ v, piSL f (Fin 2) (Matrix.toLin' M v) = Matrix.toLin' (M.map f) (piSL f (Fin m) v) := fun v => funext fun i => by simp [piSL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hbar q _, hbar (q + 1) _]; exact barBRSL_comm_d (piSL f (Fin m)) (piSL f (Fin 2)) (bcPull f rfl (dualBCEquiv R S)) (Matrix.toLin' M) (Matrix.toLin' (M.map f)) hφ hdual q x
/-- Every `2 × m` matrix `M` over `S` has its bar-expanded Buchsbaum–Rim complex isomorphic to the
base change of the universal complex over `ℤ[X_{2 × m}]` along `matrixEvalHom M`. -/
theorem genericBarBRComplex_specialization_iso {S : Type} [CommRing S] {m : ℕ}
    (M : Matrix (Fin 2) (Fin m) S) :
    Nonempty (baseChangeComplex (matrixEvalHom M) (barBRComplex (genericTwoByMLin ℤ m)) ≅
      barBRComplex (Matrix.toLin' M)) := by
  have hM : (Matrix.of fun (r : Fin 2) (c : Fin m) => (MvPolynomial.X (r, c) : TwoByMMatrixPoly ℤ m)).map (matrixEvalHom M) = M := by ext r c; simp [matrixEvalHom]
  simpa only [genericTwoByMLin, hM] using barBRComplexBaseChangeIso (matrixEvalHom M) (Matrix.of fun (r : Fin 2) (c : Fin m) => (MvPolynomial.X (r, c) : TwoByMMatrixPoly ℤ m))
private theorem exactAt_baseChange_of_flat {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) [Module.Flat R S] (C : ChainComplex (ModuleCat.{u} R) ℕ) {q : ℕ} (hex : C.ExactAt (q + 1)) : (baseChangeComplex f C).ExactAt (q + 1) := by
  have hexC : Function.Exact (C.d (q + 2) (q + 1)).hom (C.d (q + 1) q).hom := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((HomologicalComplex.exactAt_iff' C (q + 2) (q + 1) q (by simp) (by simp)).1 hex)
  have hexS : Function.Exact ((C.d (q + 2) (q + 1)).hom.baseChange S) ((C.d (q + 1) q).hom.baseChange S) := by simpa only [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact S hexC
  let S' : ShortComplex (ModuleCat.{u} S) := ShortComplex.mk (ModuleCat.ofHom ((C.d (q + 2) (q + 1)).hom.baseChange S)) (ModuleCat.ofHom ((C.d (q + 1) q).hom.baseChange S)) (ModuleCat.hom_ext (LinearMap.restrictScalars_injective R (TensorProduct.ext' fun s y => by simp [C.d_comp_d_apply])))
  have hiso : (baseChangeComplex f C).sc' (q + 2) (q + 1) q ≅ S' := ShortComplex.isoMk (extendScalarsIso f hf _) (extendScalarsIso f hf _) (extendScalarsIso f hf _) (extendScalarsIso_naturality f hf _).symm (extendScalarsIso_naturality f hf _).symm
  exact (HomologicalComplex.exactAt_iff' (baseChangeComplex f C) (q + 2) (q + 1) q (by simp) (by simp)).2 ((ShortComplex.exact_iff_of_iso hiso).2 ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S').2 hexS))
/-- Flat base change preserves positive-degree exactness of `barBRComplex`. -/
theorem barBRComplex_exactAt_of_flat_baseChange {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (M : Matrix (Fin 2) (Fin m) R)
    (hflat : letI : Algebra R S := f.toAlgebra; Module.Flat R S)
    {q : ℕ} (hex : (barBRComplex (Matrix.toLin' M)).ExactAt (q + 1)) :
    (barBRComplex (Matrix.toLin' (M.map f))).ExactAt (q + 1) := by
  let : Algebra R S := f.toAlgebra; have : Module.Flat R S := hflat; obtain ⟨e⟩ := barBRComplexBaseChangeIso f M; exact HomologicalComplex.ExactAt.of_iso (exactAt_baseChange_of_flat f rfl _ hex) e
/-- **Flat specialization of universal Buchsbaum–Rim acyclicity (`BS2` §7.6 Prop 7.13 Step 1):**
If `S` is flat over `ℤ[X_{2 × m}]` via `matrixEvalHom M`, then `barBRComplex (Matrix.toLin' M)`
is exact in all positive degrees. -/
theorem genericBarBRComplex_exactAt_of_flat {S : Type} [CommRing S] {m : ℕ}
    (M : Matrix (Fin 2) (Fin m) S)
    (hflat : letI : Algebra (TwoByMMatrixPoly ℤ m) S := (matrixEvalHom M).toAlgebra
      Module.Flat (TwoByMMatrixPoly ℤ m) S)
    (q : ℕ) : (barBRComplex (Matrix.toLin' M)).ExactAt (q + 1) := by
  have hM : (Matrix.of fun (r : Fin 2) (c : Fin m) => (MvPolynomial.X (r, c) : TwoByMMatrixPoly ℤ m)).map (matrixEvalHom M) = M := by ext r c; simp [matrixEvalHom]
  have hex := genericBarBRComplex_exactAt_int m q; rw [genericTwoByMLin] at hex; simpa only [hM] using barBRComplex_exactAt_of_flat_baseChange (matrixEvalHom M) (Matrix.of fun (r : Fin 2) (c : Fin m) => (MvPolynomial.X (r, c) : TwoByMMatrixPoly ℤ m)) hflat hex
end BaseChange
section SemilinearNaturality
variable {R S : Type u} [CommRing R] [CommRing S]
/-- Degree-`q` `σ`-semilinear map on `barBRComplex` induced by `gF : F →ₛₗ[σ] F'` and
`gV : V ≃ₛₗ[σ] V'` (**Finding F-7**: supports the `B`-action on `R_poly`). -/
noncomputable def barBRComplexSemilinearMap {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {F F' V V' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F']
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
    (gF : F →ₛₗ[σ] F') (gV : V ≃ₛₗ[σ] V') :
    ∀ q : ℕ, barBRObj R V F q →ₛₗ[σ] barBRObj S V' F' q
  | 0 => exteriorPowerSemilinearMap σ gV.toLinearMap 2
  | n + 1 =>
      { toFun := fun x s =>
          tensorSemilinearMap σ (barWordSemilinearMap gV n s)
            (exteriorPowerSemilinearMap σ gF (barWeight2 s)) (x s)
        map_add' := fun _ _ => funext fun _ => by simp
        map_smul' := fun _ _ => funext fun _ => by simp }
private theorem barWord_eq_bwSL {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gV : V ≃ₛₗ[σ] V') : ∀ n s, barWordSemilinearMap gV n s = bwSL (dualSemilinearMap gV) n s
  | 0, _ => rfl | n + 1, s => by rw [barWordSemilinearMap, bwSL, barWord_eq_bwSL gV n (Fin.init s)]
private theorem barWord_tmul {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] (gV : V ≃ₛₗ[σ] V') {n : ℕ} {s : Fin (n + 1) → Fin 2} (a : barWordMod R V n (Fin.init s)) (b : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) : barWordSemilinearMap gV (n + 1) s (a ⊗ₜ[R] b) = barWordSemilinearMap gV n (Fin.init s) a ⊗ₜ[S] exteriorPowerSemilinearMap σ (dualSemilinearMap gV) _ b := tensorSL_tmul _ _ a b
/-- `barBRComplexSemilinearMap` commutes with differentials whenever `gV ∘ φ = φ' ∘ gF`. -/
theorem barBRComplexSemilinearMap_comm_d {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {F F' V V' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F']
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
    (φ : F →ₗ[R] V) (φ' : F' →ₗ[S] V') (gF : F →ₛₗ[σ] F') (gV : V ≃ₛₗ[σ] V')
    (hφ : ∀ x, gV (φ x) = φ' (gF x)) (q : ℕ) (x : barBRObj R V F (q + 1)) :
    barBRComplexSemilinearMap gF gV q ((barBRDiff φ q).hom x) =
      (barBRDiff φ' q).hom (barBRComplexSemilinearMap gF gV (q + 1) x) := by
  have hbr : ∀ r z, barBRComplexSemilinearMap gF gV r z = barBRSL gF gV.toLinearMap (dualSemilinearMap gV) r z | 0, _ => rfl | n + 1, z => funext fun s => by simp [barBRComplexSemilinearMap, barBRSL, barWord_eq_bwSL]
  rw [hbr q, hbr (q + 1)]; exact barBRSL_comm_d gF gV.toLinearMap (dualSemilinearMap gV) φ φ' hφ (fun u v => by simp [dualSemilinearMap]) q x
private theorem extSL_id {M : Type u} [AddCommGroup M] [Module R M] (k : ℕ) (y : ⋀[R]^k M) : exteriorPowerSemilinearMap (RingHom.id R) (LinearMap.id : M →ₗ[R] M) k y = y := LinearMap.congr_fun (extSL_ext _ LinearMap.id fun v => by simp [extSL_ιMulti]) y
private theorem barWordSL_id {V : Type u} [AddCommGroup V] [Module R V] : ∀ n s (w : barWordMod R V n s), barWordSemilinearMap (LinearEquiv.refl R V) n s w = w | 0, _, _ => rfl | n + 1, s, w => by revert w; refine bw_ind' (fun _ _ h1 h2 => by simp only [map_add] at h1 h2 ⊢; rw [h1, h2]) fun a b => by have hdual : dualSemilinearMap (LinearEquiv.refl R V) = LinearMap.id := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl; rw [barWord_tmul, barWordSL_id n (Fin.init s) a, hdual, extSL_id]
/-- Identity law for `barBRComplexSemilinearMap`. -/
theorem barBRComplexSemilinearMap_id {F V : Type u}
    [AddCommGroup F] [Module R F] [AddCommGroup V] [Module R V]
    (q : ℕ) (x : barBRObj R V F q) :
    barBRComplexSemilinearMap (LinearMap.id : F →ₗ[R] F) (LinearEquiv.refl R V) q x = x := by
  cases q with | zero => exact extSL_id 2 x | succ n => funext s; simp only [barBRComplexSemilinearMap, LinearMap.coe_mk, AddHom.coe_mk]; generalize x s = z; induction z using TensorProduct.inductionOn with | add _ _ h1 h2 => rw [map_add, h1, h2] | tmul a b => rw [tensorSL_tmul, barWordSL_id n s a, extSL_id]
private theorem extSL_comp {T : Type u} [CommRing T] {σ : R →+* S} {τ : S →+* T} {στ : R →+* T} [RingHomCompTriple σ τ στ] {M M' M'' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] [AddCommGroup M''] [Module T M''] (f : M →ₛₗ[σ] M') (f' : M' →ₛₗ[τ] M'') (k : ℕ) (y : ⋀[R]^k M) : exteriorPowerSemilinearMap τ f' k (exteriorPowerSemilinearMap σ f k y) = exteriorPowerSemilinearMap στ (f'.comp f) k y := LinearMap.congr_fun (extSL_ext ((exteriorPowerSemilinearMap τ f' k).comp (exteriorPowerSemilinearMap σ f k)) (exteriorPowerSemilinearMap στ (f'.comp f) k) fun v => by simp [extSL_ιMulti]; rfl) y
private theorem barWordSL_comp {T : Type u} [CommRing T] {σ : R →+* S} {σ' : S →+* R} {τ : S →+* T} {τ' : T →+* S} {στ : R →+* T} {στ' : T →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] [RingHomInvPair τ τ'] [RingHomInvPair τ' τ] [RingHomInvPair στ στ'] [RingHomInvPair στ' στ] [RingHomCompTriple σ τ στ] [RingHomCompTriple τ' σ' στ'] {V V' V'' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] [AddCommGroup V''] [Module T V''] (gV : V ≃ₛₗ[σ] V') (gV' : V' ≃ₛₗ[τ] V'') : ∀ n s (w : barWordMod R V n s), barWordSemilinearMap gV' n s (barWordSemilinearMap gV n s w) = barWordSemilinearMap (gV.trans gV') n s w
  | 0, _, w => congrArg (· w) (RingHomCompTriple.comp_eq : τ.comp σ = στ) | n + 1, s, w => by revert w; refine bw_ind' (fun _ _ h1 h2 => by simp only [map_add] at h1 h2 ⊢; rw [h1, h2]) fun a b => by have hdual : (dualSemilinearMap gV').comp (dualSemilinearMap gV) = dualSemilinearMap (gV.trans gV') := LinearMap.ext fun u => LinearMap.ext fun w => congrArg (· (u (gV.symm (gV'.symm w)))) (RingHomCompTriple.comp_eq : τ.comp σ = στ); rw [barWord_tmul, barWord_tmul, barWord_tmul, barWordSL_comp gV gV' n (Fin.init s) a, extSL_comp, hdual]
/-- Composition law for `barBRComplexSemilinearMap`. -/
theorem barBRComplexSemilinearMap_comp {T : Type u} [CommRing T]
    {σ : R →+* S} {σ' : S →+* R} {τ : S →+* T} {τ' : T →+* S} {στ : R →+* T} {στ' : T →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    [RingHomInvPair στ στ'] [RingHomInvPair στ' στ]
    [RingHomCompTriple σ τ στ] [RingHomCompTriple τ' σ' στ']
    {F F' F'' V V' V'' : Type u}
    [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module S F'] [AddCommGroup F''] [Module T F'']
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] [AddCommGroup V''] [Module T V'']
    (gF : F →ₛₗ[σ] F') (gF' : F' →ₛₗ[τ] F'') (gV : V ≃ₛₗ[σ] V') (gV' : V' ≃ₛₗ[τ] V'')
    (q : ℕ) (x : barBRObj R V F q) :
    barBRComplexSemilinearMap gF' gV' q (barBRComplexSemilinearMap gF gV q x) =
      barBRComplexSemilinearMap (gF'.comp gF) (gV.trans gV') q x := by
  cases q with | zero => exact extSL_comp gV.toLinearMap gV'.toLinearMap 2 x | succ n => funext s; simp only [barBRComplexSemilinearMap, LinearMap.coe_mk, AddHom.coe_mk]; generalize x s = z; induction z using TensorProduct.inductionOn with | add _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2] | tmul a b => rw [tensorSL_tmul, tensorSL_tmul, tensorSL_tmul, barWordSL_comp gV gV' n s a, extSL_comp]
/-- Coordinatewise `σ`-semilinear map preserves `exteriorPowerDistinct`. -/
theorem exteriorPowerSemilinearMap_mem_distinct (σ : R →+* S) {ι : Type} [DecidableEq ι]
    {W W' : Type u} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module S W']
    (gW : W →ₛₗ[σ] W') (k : ℕ) {x : ⋀[R]^k (ι → W)} (hx : x ∈ exteriorPowerDistinct R ι W k) :
    exteriorPowerSemilinearMap σ
      { toFun := fun f i => gW (f i), map_add' := fun _ _ => funext fun _ => map_add gW _ _
        map_smul' := fun r f => funext fun i => map_smulₛₗ gW r (f i) }
      k x ∈ exteriorPowerDistinct S ι W' k := by
  refine Submodule.span_induction (fun _ ⟨e, w, hw⟩ => ?_) (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2) (fun r _ _ h1 => by rw [map_smulₛₗ]; exact (exteriorPowerDistinct S ι W' k).smul_mem (σ r) h1) hx
  rw [hw, extSL_ιMulti]; refine Submodule.subset_span ⟨e, fun p => gW (w p), ?_⟩; congr 1; funext p i; simp only [Pi.single_apply]; split_ifs with h <;> simp [h]
end SemilinearNaturality
end Lib.General.Algebra.Determinantal
