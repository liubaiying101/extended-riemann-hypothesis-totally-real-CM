module

public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# Higher Exterior Contractions and Distinct-Index Exterior Submodules

Multilinear exterior-algebra primitives for the Eagon–Northcott and bar-expanded Buchsbaum–Rim
complexes (`BS2_selfcontained_lead.md` §7.5, L748–757):
* `contractLeft1ₗ`: degree-1 interior multiplication `F* →ₗ[R] (⋀^{n+1} F →ₗ[R] ⋀^n F)`.
* `contractLeft2`: degree-2 interior multiplication `⋀² F* →ₗ[R] (⋀^{n+2} F →ₗ[R] ⋀^n F)`.
* `extAct φ s n`: pullback left action of `⋀^{s+1} V*` (`s : Fin 2`) on `⋀^{n+s+1} F → ⋀^n F`.
* `exteriorPowerDistinct R ι W k`: distinct-index submodule `⋀^k_{dist} (ι → W)` (`BS2` L754).
-/

@[expose] public section

open CliffordAlgebra

namespace Lib.General.Algebra.Determinantal

universe u

section SubsingletonRankTwo

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- If `⋀[R]^k M` is subsingleton, then `⋀[R]^m M` is subsingleton for all `m ≥ k`. -/
theorem subsingleton_exteriorPower_of_le {k m : ℕ} (hkm : k ≤ m)
    [Subsingleton (⋀[R]^k M)] : Subsingleton (⋀[R]^m M) := by
  have hk0 : (⋀[R]^k M) = ⊥ := by
    ext x; simp only [Submodule.mem_bot]
    exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[R]^k M) 0), fun hx => hx ▸ zero_mem _⟩
  have hm0 : (⋀[R]^m M) = ⊥ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [ExteriorAlgebra.exteriorPower, pow_add, ← ExteriorAlgebra.exteriorPower, hk0, Submodule.bot_mul]
  exact ⟨fun a b => Subtype.ext ((by simpa [hm0] using a.property : a.val = 0).trans (by simpa [hm0] using b.property : b.val = 0).symm)⟩

/-- Any module with a `Fin 2`-basis has vanishing `⋀³`. -/
theorem subsingleton_exteriorPower_three_of_basis_fin_two (b : Module.Basis (Fin 2) R M) :
    Subsingleton (⋀[R]^3 M) := by
  let b3 := b.exteriorPower 3
  have hempty : IsEmpty (Set.powersetCard (Fin 2) 3) := ⟨fun s => by
    have hle := Finset.card_le_univ s.1; rw [s.2, Fintype.card_fin] at hle; omega⟩
  exact ⟨fun x y => b3.repr.injective (Finsupp.ext fun i => (hempty.false i).elim)⟩

instance instSubsingletonExteriorPowerThreeFinTwo :
    Subsingleton (⋀[R]^3 (Fin 2 → R)) :=
  subsingleton_exteriorPower_three_of_basis_fin_two (Pi.basisFun R (Fin 2))

instance instSubsingletonExteriorPowerThreeDualFinTwo :
    Subsingleton (⋀[R]^3 (Module.Dual R (Fin 2 → R))) :=
  subsingleton_exteriorPower_three_of_basis_fin_two (Pi.basisFun R (Fin 2)).dualBasis

end SubsingletonRankTwo

section Contraction

variable {R F V : Type u} [CommRing R] [AddCommGroup F] [Module R F]
  [AddCommGroup V] [Module R V]

/-- Degree-1 interior multiplication `F* →ₗ[R] (⋀^{n+1} F →ₗ[R] ⋀^n F)`. -/
noncomputable def contractLeft1ₗ (n : ℕ) :
    Module.Dual R F →ₗ[R] (⋀[R]^(n + 1) F →ₗ[R] ⋀[R]^n F) where
  toFun u := TauCeti.koszulDifferential u n
  map_add' u v := LinearMap.ext fun x => Subtype.ext <| by
    simp only [LinearMap.add_apply, Submodule.coe_add, TauCeti.coe_koszulDifferential_apply,
      map_add]
  map_smul' c u := LinearMap.ext fun x => Subtype.ext <| by
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul,
      TauCeti.coe_koszulDifferential_apply, map_smul]

@[simp]
theorem contractLeft1ₗ_apply (u : Module.Dual R F) (n : ℕ) :
    contractLeft1ₗ (R := R) (F := F) n u = TauCeti.koszulDifferential u n := rfl

/-- Anticommutativity of degree-1 contractions: `ι_u ∘ ι_v + ι_v ∘ ι_u = 0`. -/
theorem contractLeft1_comp_antisymm (u v : Module.Dual R F) (n : ℕ) :
    TauCeti.koszulDifferential u n ∘ₗ TauCeti.koszulDifferential v (n + 1) +
      TauCeti.koszulDifferential v n ∘ₗ TauCeti.koszulDifferential u (n + 1) = 0 := by
  have h := TauCeti.koszulDifferential_comp_koszulDifferential (u + v) n
  have hadd : TauCeti.koszulDifferential (u + v) n ∘ₗ TauCeti.koszulDifferential (u + v) (n + 1) =
      TauCeti.koszulDifferential u n ∘ₗ TauCeti.koszulDifferential u (n + 1) +
      TauCeti.koszulDifferential u n ∘ₗ TauCeti.koszulDifferential v (n + 1) +
      TauCeti.koszulDifferential v n ∘ₗ TauCeti.koszulDifferential u (n + 1) +
      TauCeti.koszulDifferential v n ∘ₗ TauCeti.koszulDifferential v (n + 1) := by
    simp only [← contractLeft1ₗ_apply, map_add, LinearMap.add_comp, LinearMap.comp_add]; abel
  rw [hadd, TauCeti.koszulDifferential_comp_koszulDifferential u n,
    TauCeti.koszulDifferential_comp_koszulDifferential v n, zero_add, add_zero] at h
  exact h

/-- Bilinear alternating map `(u, v) ↦ ι_u ∘ ι_v` defining degree-2 interior multiplication. -/
noncomputable def contractLeft2Alt (n : ℕ) :
    (Module.Dual R F) [⋀^Fin 2]→ₗ[R] (⋀[R]^(n + 2) F →ₗ[R] ⋀[R]^n F) :=
  AlternatingMap.mk
    { toFun := fun v => TauCeti.koszulDifferential (v 0) n ∘ₗ
        TauCeti.koszulDifferential (v 1) (n + 1)
      map_update_add' := fun v i x y => by
        fin_cases i
        · simp [← contractLeft1ₗ_apply, LinearMap.add_comp]
        · simp [← contractLeft1ₗ_apply, LinearMap.comp_add]
      map_update_smul' := fun v i c x => by
        fin_cases i
        · simp [← contractLeft1ₗ_apply, LinearMap.smul_comp]
        · simp [← contractLeft1ₗ_apply, LinearMap.comp_smul] }
    (fun v i j hv hij => by
      have h01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hv | exact hv.symm
      dsimp only; rw [h01]; exact TauCeti.koszulDifferential_comp_koszulDifferential (v 1) n)

/-- Degree-2 interior multiplication `⋀² F* →ₗ[R] (⋀^{n+2} F →ₗ[R] ⋀^n F)`. -/
noncomputable def contractLeft2 (n : ℕ) :
    ⋀[R]^2 (Module.Dual R F) →ₗ[R] (⋀[R]^(n + 2) F →ₗ[R] ⋀[R]^n F) :=
  exteriorPower.alternatingMapLinearEquiv (contractLeft2Alt (R := R) (F := F) n)

@[simp]
theorem contractLeft2_ιMulti (n : ℕ) (u v : Module.Dual R F) :
    contractLeft2 (R := R) (F := F) n (exteriorPower.ιMulti R 2 ![u, v]) =
      TauCeti.koszulDifferential u n ∘ₗ TauCeti.koszulDifferential v (n + 1) := by
  simp [contractLeft2, contractLeft2Alt]

/-- Wedge multiplication `⋀¹ M →ₗ[R] ⋀¹ M →ₗ[R] ⋀² M`. -/
noncomputable def wedge11 (M : Type u) [AddCommGroup M] [Module R M] :
    ⋀[R]^1 M →ₗ[R] ⋀[R]^1 M →ₗ[R] ⋀[R]^2 M :=
  LinearMap.mk₂ R
    (fun a b => exteriorPower.ιMulti R 2
      ![exteriorPower.oneEquiv R M a, exteriorPower.oneEquiv R M b])
    (fun _ _ _ => Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe, add_mul])
    (fun _ _ _ => Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe])
    (fun _ _ _ => Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe, mul_add])
    (fun _ _ _ => Subtype.ext <| by simp [exteriorPower.ιMulti_apply_coe])

/-- Pullback left action of `⋀^{s+1} V*` (`s : Fin 2`) on `⋀^{n+(s+1)} F → ⋀^n F` along
`φ : F →ₗ[R] V` (`BS2` L748). -/
noncomputable def extAct (φ : F →ₗ[R] V) :
    ∀ (s : Fin 2) (n : ℕ),
      ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R] (⋀[R]^(n + (s.val + 1)) F →ₗ[R] ⋀[R]^n F)
  | ⟨0, _⟩, n =>
      ((contractLeft1ₗ (R := R) (F := F) n).comp φ.dualMap).comp
        (exteriorPower.oneEquiv R (Module.Dual R V)).toLinearMap
  | ⟨1, _⟩, n =>
      (contractLeft2 (R := R) (F := F) n).comp (exteriorPower.map 2 φ.dualMap)

/-- Associativity of degree-1 actions: `α · (β · y) = (α ∧ β) · y`. -/
theorem extAct_zero_comp_zero (φ : F →ₗ[R] V) (n : ℕ)
    (α β : ⋀[R]^1 (Module.Dual R V)) (y : ⋀[R]^(n + 2) F) :
    extAct φ 0 n α (extAct φ 0 (n + 1) β y) = extAct φ 1 n (wedge11 _ α β) y := by
  dsimp [extAct, wedge11]
  rw [exteriorPower.map_apply_ιMulti_two, contractLeft2_ιMulti]
  rfl

private noncomputable def contractLeft3Alt (n : ℕ) :
    (Module.Dual R F) [⋀^Fin 3]→ₗ[R] (⋀[R]^(n + 3) F →ₗ[R] ⋀[R]^n F) :=
  let h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  let h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  let h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  let fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k.val) with h | h
    · exact Or.inl (Fin.ext h.symm)
    · rcases Nat.eq_or_lt_of_le h with h1 | h1
      · exact Or.inr (Or.inl (Fin.ext h1.symm))
      · exact Or.inr (Or.inr (Fin.ext (by have := k.isLt; omega)))
  AlternatingMap.mk
    { toFun := fun v => TauCeti.koszulDifferential (v 0) n ∘ₗ
        TauCeti.koszulDifferential (v 1) (n + 1) ∘ₗ TauCeti.koszulDifferential (v 2) (n + 2)
      map_update_add' := fun v i x y => by
        rcases fin3 i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne h01.symm,
            Function.update_of_ne h02.symm, ← contractLeft1ₗ_apply, map_add, LinearMap.add_comp]
        · simp only [Function.update_of_ne h01, Function.update_self,
            Function.update_of_ne h12.symm, ← contractLeft1ₗ_apply, map_add, LinearMap.comp_add,
            LinearMap.add_comp]
        · simp only [Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self,
            ← contractLeft1ₗ_apply, map_add, LinearMap.comp_add]
      map_update_smul' := fun v i c x => by
        rcases fin3 i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne h01.symm,
            Function.update_of_ne h02.symm, ← contractLeft1ₗ_apply, map_smul, LinearMap.smul_comp,
            RingHom.id_apply]
        · simp only [Function.update_of_ne h01, Function.update_self,
            Function.update_of_ne h12.symm, ← contractLeft1ₗ_apply, map_smul, LinearMap.comp_smul,
            LinearMap.smul_comp, RingHom.id_apply]
        · simp only [Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self,
            ← contractLeft1ₗ_apply, map_smul, LinearMap.comp_smul, RingHom.id_apply] }
    (fun v i j hv hij => by
      dsimp only
      have h_eq : v 0 = v 1 ∨ v 1 = v 2 ∨ v 0 = v 2 := by
        rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hij
          | exact Or.inl hv
          | exact Or.inl hv.symm
          | exact Or.inr (Or.inl hv)
          | exact Or.inr (Or.inl hv.symm)
          | exact Or.inr (Or.inr hv)
          | exact Or.inr (Or.inr hv.symm)
      rcases h_eq with h | h | h
      · rw [h, ← LinearMap.comp_assoc, TauCeti.koszulDifferential_comp_koszulDifferential,
          LinearMap.zero_comp]
      · rw [h, TauCeti.koszulDifferential_comp_koszulDifferential, LinearMap.comp_zero]
      · rw [h]
        have hc := congrArg (TauCeti.koszulDifferential (v 2) n ∘ₗ ·)
          (contractLeft1_comp_antisymm (v 1) (v 2) (n + 1))
        simp only [LinearMap.comp_add, LinearMap.comp_zero, ← LinearMap.comp_assoc,
          TauCeti.koszulDifferential_comp_koszulDifferential, LinearMap.zero_comp, add_zero] at hc
        rwa [LinearMap.comp_assoc] at hc)

private noncomputable def contractLeft3 (n : ℕ) :
    ⋀[R]^3 (Module.Dual R F) →ₗ[R] (⋀[R]^(n + 3) F →ₗ[R] ⋀[R]^n F) :=
  exteriorPower.alternatingMapLinearEquiv (contractLeft3Alt (R := R) (F := F) n)

private theorem contractLeft3_map_ιMulti_eq_zero (φ : F →ₗ[R] V)
    [Subsingleton (⋀[R]^3 (Module.Dual R V))] (n : ℕ) (u v w : Module.Dual R V) :
    TauCeti.koszulDifferential (φ.dualMap u) n ∘ₗ
      TauCeti.koszulDifferential (φ.dualMap v) (n + 1) ∘ₗ
      TauCeti.koszulDifferential (φ.dualMap w) (n + 2) = 0 := by
  have h0 : exteriorPower.ιMulti R 3 ![u, v, w] = 0 := Subsingleton.elim _ 0
  have h1 := congrArg (fun γ => contractLeft3 (R := R) (F := F) n (exteriorPower.map 3 φ.dualMap γ)) h0
  rw [map_zero, map_zero, exteriorPower.map_apply_ιMulti, contractLeft3,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h1
  simpa [contractLeft3Alt] using h1

private theorem extAct_one_comp_eq_zero_aux (φ : F →ₗ[R] V)
    [Subsingleton (⋀[R]^3 (Module.Dual R V))] (n : ℕ)
    (α : ⋀[R]^2 (Module.Dual R V)) (w : Module.Dual R V) (y : ⋀[R]^(n + 3) F) :
    extAct φ 1 n α (TauCeti.koszulDifferential (φ.dualMap w) (n + 2) y) = 0 := by
  dsimp [extAct]
  induction exteriorPower.mem_span_ιMulti α using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    rw [hv, exteriorPower.map_apply_ιMulti_two, contractLeft2_ιMulti]
    exact LinearMap.congr_fun (contractLeft3_map_ιMulti_eq_zero φ n (v 0) (v 1) w) y
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h => simp [h]

/-- Vanishing of degree `≥ 3` compositions when `⋀³ V* = 0`. -/
theorem extAct_comp_eq_zero_of_three_le (φ : F →ₗ[R] V) [Subsingleton (⋀[R]^3 (Module.Dual R V))]
    (s t : Fin 2) (hst : 3 ≤ (s.val + 1) + (t.val + 1)) (n : ℕ)
    (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (β : ⋀[R]^(t.val + 1) (Module.Dual R V))
    (y : ⋀[R]^(n + (s.val + 1) + (t.val + 1)) F) :
    extAct φ s n α (extAct φ t (n + (s.val + 1)) β y) = 0 := by
  fin_cases s <;> fin_cases t
  · simp at hst
  · dsimp [extAct]
    induction exteriorPower.mem_span_ιMulti β using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      rw [hv, exteriorPower.map_apply_ιMulti_two, contractLeft2_ιMulti]
      exact LinearMap.congr_fun (contractLeft3_map_ιMulti_eq_zero φ n
        (exteriorPower.oneEquiv R (Module.Dual R V) α) (v 0) (v 1)) y
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h => simp [h]
  · exact extAct_one_comp_eq_zero_aux φ n α _ y
  · dsimp [extAct]
    induction exteriorPower.mem_span_ιMulti β using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, rfl⟩ := h
      have hw : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
      rw [hw, exteriorPower.map_apply_ιMulti_two, contractLeft2_ιMulti, LinearMap.comp_apply]
      exact extAct_one_comp_eq_zero_aux φ n α (w 0) _
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h => simp [h]

/-- Naturality of `extAct` under a linear map `g : F' →ₗ[R] F`. -/
theorem extAct_map {F' : Type u} [AddCommGroup F'] [Module R F']
    (φ : F →ₗ[R] V) (g : F' →ₗ[R] F) (s : Fin 2) (n : ℕ)
    (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (y : ⋀[R]^(n + (s.val + 1)) F') :
    extAct φ s n α (exteriorPower.map (n + (s.val + 1)) g y) =
      exteriorPower.map n g (extAct (φ ∘ₗ g) s n α y) := by
  fin_cases s
  · dsimp [extAct]
    rw [TauCeti.koszulDifferential_map]
    rfl
  · dsimp [extAct]
    have hmap : exteriorPower.map 2 (φ ∘ₗ g).dualMap α =
        exteriorPower.map 2 g.dualMap (exteriorPower.map 2 φ.dualMap α) := by
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]; rfl
    rw [hmap]
    generalize exteriorPower.map 2 φ.dualMap α = β
    induction exteriorPower.mem_span_ιMulti β using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      rw [hv, exteriorPower.map_apply_ιMulti_two, contractLeft2_ιMulti, contractLeft2_ιMulti]
      simp only [LinearMap.comp_apply, TauCeti.koszulDifferential_map]
      rfl
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h => simp [h]

/-- When `⋀³ V = 0`, `⋀² φ ∘ (α · -)` vanishes for every `α ∈ ⋀^{s+1} V*` (`BS2` L753). -/
theorem exteriorPower_map_two_comp_extAct (φ : F →ₗ[R] V) [Subsingleton (⋀[R]^3 V)]
    (s : Fin 2) (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) (y : ⋀[R]^(2 + (s.val + 1)) F) :
    exteriorPower.map 2 φ (extAct φ s 2 α y) = 0 := by
  have : Subsingleton (⋀[R]^(2 + (s.val + 1)) V) :=
    subsingleton_exteriorPower_of_le (by omega : 3 ≤ 2 + (s.val + 1))
  have h := extAct_map (LinearMap.id : V →ₗ[R] V) φ s 2 α y
  rw [LinearMap.id_comp] at h
  rw [← h, Subsingleton.elim (exteriorPower.map (2 + (s.val + 1)) φ y) 0, map_zero]

end Contraction

section DistinctSubmodule

variable (R : Type u) [CommRing R] (ι : Type) [DecidableEq ι]
  (W : Type u) [AddCommGroup W] [Module R W]

/-- The distinct-index exterior power submodule `⋀^k_{dist} (ι → W) ⊆ ⋀^k (ι → W)`
generated by wedges `w₀ e_{σ 0} ∧ ⋯ ∧ w_{k-1} e_{σ (k-1)}` with pairwise distinct `σ p ∈ ι`
(`BS2` §7.5, L754). -/
noncomputable def exteriorPowerDistinct (k : ℕ) : Submodule R (⋀[R]^k (ι → W)) :=
  Submodule.span R { x |
    ∃ (σ : Fin k ↪ ι) (w : Fin k → W),
      x = exteriorPower.ιMulti R k (fun p => Pi.single (σ p) (w p)) }

/-- Degree-1 contraction preserves the distinct-index submodule (`BS2` L756). -/
theorem contractLeft1_mem_distinct (u : Module.Dual R (ι → W)) (k : ℕ)
    {x : ⋀[R]^(k + 1) (ι → W)} (hx : x ∈ exteriorPowerDistinct R ι W (k + 1)) :
    TauCeti.koszulDifferential u k x ∈ exteriorPowerDistinct R ι W k := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨σ, w, rfl⟩ := h
    rw [TauCeti.koszulDifferential_ιMulti]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨σ ∘ i.succAbove, σ.injective.comp Fin.succAbove_right_injective⟩,
      fun p => w (i.succAbove p), rfl⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- Pullback exterior action `extAct` preserves the distinct-index submodule (`BS2` L756). -/
theorem extAct_mem_distinct {V : Type u} [AddCommGroup V] [Module R V]
    (φ : (ι → W) →ₗ[R] V) (s : Fin 2) (k : ℕ)
    (α : ⋀[R]^(s.val + 1) (Module.Dual R V)) {x : ⋀[R]^(k + (s.val + 1)) (ι → W)}
    (hx : x ∈ exteriorPowerDistinct R ι W (k + (s.val + 1))) :
    extAct φ s k α x ∈ exteriorPowerDistinct R ι W k := by
  fin_cases s
  · exact contractLeft1_mem_distinct R ι W _ k hx
  · dsimp [extAct]
    generalize exteriorPower.map 2 φ.dualMap α = β
    induction exteriorPower.mem_span_ιMulti β using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      rw [hv, contractLeft2_ιMulti, LinearMap.comp_apply]
      exact contractLeft1_mem_distinct R ι W (v 0) k
        (contractLeft1_mem_distinct R ι W (v 1) (k + 1) hx)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h => simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h

/-- Any linear map `j : R →ₗ[R] W` maps `⋀^k (ι → R)` into `⋀^k_{dist} (ι → W)` (`BS2` L757). -/
theorem exteriorPower_map_pi_mem_distinct [Fintype ι]
    (j : R →ₗ[R] W) (k : ℕ) (x : ⋀[R]^k (ι → R)) :
    exteriorPower.map k (LinearMap.pi fun i => j.comp (LinearMap.proj i)) x ∈
      exteriorPowerDistinct R ι W k := by
  let s : Set (ι → R) := Set.range (fun i : ι => Pi.single i (1 : R))
  have hs : Submodule.span R s = ⊤ := eq_top_iff.mpr fun z _ => by
    rw [show z = ∑ i : ι, z i • Pi.single i (1 : R) by
      ext i'; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hx : x ∈ Submodule.span R (exteriorPower.ιMulti R k '' {a | Set.range a ⊆ s}) :=
    exteriorPower.ιMulti_span_of_span R k (ι → R) hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    rw [exteriorPower.map_apply_ιMulti]
    have hσ : ∀ p : Fin k, ∃ i : ι, a p = Pi.single i (1 : R) := fun p =>
      let ⟨i, hi⟩ := ha ⟨p, rfl⟩; ⟨i, hi.symm⟩
    choose σ hσ using hσ
    have hfa : (LinearMap.pi fun i => j.comp (LinearMap.proj i)) ∘ a =
        fun p => Pi.single (σ p) (j 1) := by
      ext p i; simp [hσ p, Pi.single_apply]; split_ifs <;> simp
    rw [hfa]
    by_cases hinj : Function.Injective σ
    · exact Submodule.subset_span ⟨⟨σ, hinj⟩, fun _ => j 1, rfl⟩
    · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hinj
      have heq : (fun r => (Pi.single (σ r) (j 1) : ι → W)) p =
          (fun r => (Pi.single (σ r) (j 1) : ι → W)) q := by dsimp only; rw [hpq]
      rw [(exteriorPower.ιMulti R k).map_eq_zero_of_eq _ heq hne]
      exact zero_mem _
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end DistinctSubmodule

end Lib.General.Algebra.Determinantal
