module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs

/-!
# Split-place local orbital matching

Proves `split_local_orbital_matching`: at a split place `u` (including `S \ {v}` and `q₀`),
placing `φ₀` at coordinate `0` and `1_{K_u}` at coordinates `1 .. p-1` matches `localOrbitalSum`
of `φ₀` at `γ = splitNorm δ` identically.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section SplitMatching

variable {F : Type} [Field F] [NumberField F]

private abbrev splitGL (u : New.FinPlace F) := GL (Fin 2) (New.LocField u)
private abbrev splitSc (u : New.FinPlace F) := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := New.LocField u)

private lemma split_sc_inv_comm {u : New.FinPlace F} (z : (New.LocField u)ˣ) (g : splitGL u) : (splitSc u z)⁻¹ * g = g * (splitSc u z)⁻¹ := by rw [← (splitSc u).map_inv, Matrix.GeneralLinearGroup.scalar_commute, (splitSc u).map_inv]

private lemma split_hω_unit {u : New.FinPlace F} (ω_u : (New.LocField u)ˣ →* ℂˣ) (K_u : Subgroup (splitGL u)) (g₀ : splitGL u)
    (hω : ∀ z : (New.LocField u)ˣ, splitSc u z * g₀ ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) → ω_u z = 1)
    {z : (New.LocField u)ˣ} (hz : splitSc u z * (1 : splitGL u) ∈ (K_u : Set (splitGL u)) * {1} * (K_u : Set (splitGL u))) : ω_u z = 1 := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hzk⟩ := mem_doubleCoset.mp hz; rw [mul_one] at hzk
  exact hω z (mem_doubleCoset.mpr ⟨_, by rw [hzk, mul_one]; exact K_u.mul_mem hk₁ hk₂, 1, K_u.one_mem, (mul_one _).symm⟩)

private lemma split_testFn_scalar_mul {u : New.FinPlace F} (ω_u : (New.LocField u)ˣ →* ℂˣ) (K_u : Subgroup (splitGL u)) (g₀ : splitGL u)
    (hω : ∀ z : (New.LocField u)ˣ, splitSc u z * g₀ ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) → ω_u z = 1)
    (z : (New.LocField u)ˣ) {k₁ k₂ g : splitGL u} (hk₁ : k₁ ∈ K_u) (hk₂ : k₂ ∈ K_u) :
    localDoubleCosetTestFn ω_u K_u g₀ (splitSc u z * k₁ * g * k₂) = (ω_u z : ℂ)⁻¹ * localDoubleCosetTestFn ω_u K_u g₀ g := by
  classical
  have hwell : ∀ w₁ w₂ : (New.LocField u)ˣ, ∀ x : splitGL u, (splitSc u w₁)⁻¹ * x ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) →
      (splitSc u w₂)⁻¹ * x ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) → ω_u w₁ = ω_u w₂ := fun w₁ w₂ x h₁ h₂ ↦ by
    obtain ⟨a₁, ha₁, b₁, hb₁, hx₁⟩ := mem_doubleCoset.mp h₁; obtain ⟨a₂, ha₂, b₂, hb₂, hx₂⟩ := mem_doubleCoset.mp h₂
    have hmul : splitSc u w₁ * (a₁ * g₀ * b₁) = splitSc u w₂ * (a₂ * g₀ * b₂) := by rw [← hx₁, ← hx₂, mul_inv_cancel_left, mul_inv_cancel_left]
    have h1 := hω (w₂⁻¹ * w₁) (mem_doubleCoset.mpr ⟨a₁⁻¹ * a₂, K_u.mul_mem (K_u.inv_mem ha₁) ha₂, b₂ * b₁⁻¹, K_u.mul_mem hb₂ (K_u.inv_mem hb₁), by
      have s1 : (splitSc u w₂)⁻¹ * (a₁⁻¹ * (splitSc u w₁ * (a₁ * g₀ * b₁)) * b₁⁻¹) = splitSc u (w₂⁻¹ * w₁) * g₀ := by simp only [mul_assoc, map_mul, map_inv]; rw [← mul_assoc a₁⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute w₁ a₁⁻¹]; simp [mul_assoc]
      have s2 : (splitSc u w₂)⁻¹ * (a₁⁻¹ * (splitSc u w₂ * (a₂ * g₀ * b₂)) * b₁⁻¹) = a₁⁻¹ * a₂ * g₀ * (b₂ * b₁⁻¹) := by simp only [mul_assoc]; rw [← mul_assoc a₁⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute w₂ a₁⁻¹]; simp [mul_assoc]
      rw [← s1, hmul, s2]⟩)
    rw [map_mul, map_inv] at h1; exact (inv_mul_eq_one.mp h1).symm
  have hshift : ∀ (w : (New.LocField u)ˣ) (x : splitGL u), (splitSc u (z * w))⁻¹ * (splitSc u z * k₁ * x * k₂) = k₁ * ((splitSc u w)⁻¹ * x) * k₂ := fun w x ↦ by
    rw [map_mul, mul_inv_rev]; simp only [mul_assoc, inv_mul_cancel_left]; rw [← mul_assoc (splitSc u w)⁻¹ k₁, split_sc_inv_comm w k₁]; simp [mul_assoc]
  have hmem_iff : (∃ w, (splitSc u w)⁻¹ * (splitSc u z * k₁ * g * k₂) ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u))) ↔
      (∃ w, (splitSc u w)⁻¹ * g ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u))) := ⟨fun ⟨w, hw⟩ ↦ by
    obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp hw
    refine ⟨z⁻¹ * w, mem_doubleCoset.mpr ⟨k₁⁻¹ * a, K_u.mul_mem (K_u.inv_mem hk₁) ha, b * k₂⁻¹, K_u.mul_mem hb (K_u.inv_mem hk₂), ?_⟩⟩
    have h' : (splitSc u (z⁻¹ * w))⁻¹ * g = k₁⁻¹ * ((splitSc u w)⁻¹ * (splitSc u z * k₁ * g * k₂)) * k₂⁻¹ := by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv]; simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [← mul_assoc (splitSc u z) k₁ g, Matrix.GeneralLinearGroup.scalar_commute z k₁, mul_assoc k₁ (splitSc u z) g, ← mul_assoc (splitSc u w)⁻¹ k₁, split_sc_inv_comm w k₁, mul_assoc k₁, inv_mul_cancel_left]
    rw [h', h]; simp [mul_assoc], fun ⟨w, hw⟩ ↦ by
    obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp hw
    exact ⟨z * w, mem_doubleCoset.mpr ⟨k₁ * a, K_u.mul_mem hk₁ ha, b * k₂, K_u.mul_mem hb hk₂, by rw [hshift w g, h]; simp [mul_assoc]⟩⟩⟩
  by_cases hg : ∃ w, (splitSc u w)⁻¹ * g ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u))
  · have hg' := hmem_iff.mpr hg; simp only [localDoubleCosetTestFn, hg, hg', ↓reduceDIte]
    obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp hg.choose_spec
    rw [hwell hg'.choose (z * hg.choose) _ hg'.choose_spec (mem_doubleCoset.mpr ⟨k₁ * a, K_u.mul_mem hk₁ ha, b * k₂, K_u.mul_mem hb hk₂, by rw [hshift hg.choose g, h]; simp [mul_assoc]⟩), map_mul, Units.val_mul, mul_inv]
  · simp only [localDoubleCosetTestFn, hg, mt hmem_iff.mp hg, ↓reduceDIte, mul_zero]

private lemma split_testFn_one {u : New.FinPlace F} (ω_u : (New.LocField u)ˣ →* ℂˣ) (K_u : Subgroup (splitGL u)) (g₀ : splitGL u)
    (hω : ∀ z : (New.LocField u)ˣ, splitSc u z * g₀ ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) → ω_u z = 1) : localDoubleCosetTestFn ω_u K_u 1 1 = 1 := by
  have hex : ∃ z : (New.LocField u)ˣ, (splitSc u z)⁻¹ * (1 : splitGL u) ∈ (K_u : Set (splitGL u)) * {1} * (K_u : Set (splitGL u)) := ⟨1, mem_doubleCoset.mpr ⟨1, K_u.one_mem, 1, K_u.one_mem, by simp⟩⟩
  simp only [localDoubleCosetTestFn, hex, ↓reduceDIte]
  have h1 := split_hω_unit ω_u K_u g₀ hω (z := (hex.choose)⁻¹) (by simpa [map_inv, mul_one] using hex.choose_spec)
  rw [map_inv, inv_eq_one] at h1; rw [h1]; simp

private lemma split_mem_locCenter_sup {u : New.FinPlace F} (K_u : Subgroup (splitGL u)) {k : splitGL u} :
    k ∈ locCenter u ⊔ K_u ↔ ∃ (z : (New.LocField u)ˣ) (k' : splitGL u), k' ∈ K_u ∧ k = splitSc u z * k' := by
  let S : Subgroup (splitGL u) :=
    { carrier := {g | ∃ z : (New.LocField u)ˣ, ∃ k' ∈ K_u, g = splitSc u z * k'}, one_mem' := ⟨1, 1, K_u.one_mem, by simp⟩
      mul_mem' := by rintro _ _ ⟨za, ka, hka, rfl⟩ ⟨zb, kb, hkb, rfl⟩; exact ⟨za * zb, ka * kb, K_u.mul_mem hka hkb, by rw [map_mul, mul_assoc (splitSc u za), ← mul_assoc ka (splitSc u zb) kb, ← Matrix.GeneralLinearGroup.scalar_commute zb ka]; simp [mul_assoc]⟩
      inv_mem' := by rintro _ ⟨za, ka, hka, rfl⟩; exact ⟨za⁻¹, ka⁻¹, K_u.inv_mem hka, by rw [mul_inv_rev, ← (splitSc u).map_inv, Matrix.GeneralLinearGroup.scalar_commute]⟩ }
  have hle : locCenter u ⊔ K_u ≤ S := sup_le (by rintro _ ⟨z, rfl⟩; exact ⟨z, 1, K_u.one_mem, (mul_one _).symm⟩) (fun k hk ↦ ⟨1, k, hk, by simp⟩)
  exact ⟨fun hk ↦ hle hk, fun ⟨_, _, hk', h⟩ ↦ h ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right hk')⟩

private lemma split_zk_pi_eq {u : New.FinPlace F} {p : ℕ} (K_u : Subgroup (splitGL u)) :
    Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K_u) = Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ K_u) := by
  refine le_antisymm (sup_le (fun _ hf _ hi ↦ Subgroup.mem_sup_left (hf _ hi)) (fun _ hf _ hi ↦ Subgroup.mem_sup_right (hf _ hi))) fun m hm ↦ ?_
  choose z k hk hm_eq using fun i ↦ (split_mem_locCenter_sup K_u).mp (hm i (Set.mem_univ i))
  rw [show m = (fun i ↦ splitSc u (z i)) * k from funext hm_eq]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left fun i _ ↦ ⟨z i, rfl⟩) (Subgroup.mem_sup_right fun i _ ↦ hk i)

private lemma split_Phi_twisted_conj {u : New.FinPlace F} {p : ℕ} (hp : p.Prime) (ω_u : (New.LocField u)ˣ →* ℂˣ) (K_u : Subgroup (splitGL u)) (g₀ : splitGL u)
    (hω : ∀ z : (New.LocField u)ˣ, splitSc u z * g₀ ∈ (K_u : Set (splitGL u)) * {g₀} * (K_u : Set (splitGL u)) → ω_u z = 1)
    {m g : Fin p → splitGL u} (hm : m ∈ Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K_u)) :
    localDoubleCosetTestFn ω_u K_u g₀ ((m⁻¹ * g * splitShift hp.pos m) ⟨0, hp.pos⟩) * ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn ω_u K_u 1 ((m⁻¹ * g * splitShift hp.pos m) i.1) =
      localDoubleCosetTestFn ω_u K_u g₀ (g ⟨0, hp.pos⟩) * ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn ω_u K_u 1 (g i.1) := by
  rw [split_zk_pi_eq] at hm; choose z k hk hm_eq using fun i ↦ (split_mem_locCenter_sup K_u).mp (hm i (Set.mem_univ i))
  let next : Fin p → Fin p := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
  have hcoord : ∀ i : Fin p, (m⁻¹ * g * splitShift hp.pos m) i = splitSc u ((z i)⁻¹ * z (next i)) * (k i)⁻¹ * g i * k (next i) := fun i ↦ by
    have hn := hm_eq (next i); change (m i)⁻¹ * g i * m (next i) = _; rw [hm_eq i, hn, mul_inv_rev, map_mul, map_inv]; simp only [mul_assoc]
    rw [← mul_assoc (k i)⁻¹, ← split_sc_inv_comm (z i) (k i)⁻¹, mul_assoc (splitSc u (z i))⁻¹]; congr 1
    rw [← mul_assoc (g i), ← Matrix.GeneralLinearGroup.scalar_commute (z (next i)) (g i), mul_assoc (splitSc u (z (next i))), ← mul_assoc (k i)⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute (z (next i)) (k i)⁻¹, mul_assoc]
  have h0 := hcoord ⟨0, hp.pos⟩ ▸ split_testFn_scalar_mul ω_u K_u g₀ hω ((z ⟨0, hp.pos⟩)⁻¹ * z (next ⟨0, hp.pos⟩)) (K_u.inv_mem (hk _)) (hk _)
  have hi : ∀ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn ω_u K_u 1 ((m⁻¹ * g * splitShift hp.pos m) i.1) = (ω_u ((z i.1)⁻¹ * z (next i.1)) : ℂ)⁻¹ * localDoubleCosetTestFn ω_u K_u 1 (g i.1) :=
    fun i ↦ hcoord i.1 ▸ split_testFn_scalar_mul ω_u K_u 1 (fun _ ↦ split_hω_unit ω_u K_u g₀ hω) _ (K_u.inv_mem (hk _)) (hk _)
  rw [h0, Finset.prod_congr rfl fun i _ ↦ hi i, Finset.prod_mul_distrib, show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring]
  let c : Fin p → ℂ := fun i ↦ (ω_u ((z i)⁻¹ * z (next i)) : ℂ)⁻¹
  have hnext_bij : Function.Bijective next := Function.bijective_iff_has_inverse.mpr ⟨fun i ↦ ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩,
    fun i ↦ Fin.ext (by have hi1 := i.2; have hp1 := hp.pos; simp only [next]; rw [Nat.mod_add_mod, show i.1 + 1 + (p - 1) = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi1]),
    fun i ↦ Fin.ext (by have hi1 := i.2; have hp1 := hp.pos; simp only [next]; rw [Nat.mod_add_mod, show i.1 + (p - 1) + 1 = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi1])⟩
  have hsc : c ⟨0, hp.pos⟩ * ∏ i : {i : Fin p // i.1 ≠ 0}, c i.1 = 1 := by
    rw [← Finset.prod_subtype (Finset.univ.erase ⟨0, hp.pos⟩) (fun i ↦ by simp [Fin.ext_iff]) c, Finset.mul_prod_erase Finset.univ c (Finset.mem_univ ⟨0, hp.pos⟩)]
    have hprod_c : ∏ i : Fin p, c i = ((ω_u (∏ i : Fin p, ((z i)⁻¹ * z (next i))) : ℂˣ) : ℂ)⁻¹ := by simp only [c, Finset.prod_inv_distrib, map_prod]; congr 1; exact (map_prod (Units.coeHom ℂ) _ _).symm
    have hunit_prod : ∏ i : Fin p, ((z i)⁻¹ * z (next i)) = 1 := by rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Fintype.prod_bijective next hnext_bij _ _ (fun _ ↦ rfl), inv_mul_cancel]
    rw [hprod_c, hunit_prod, map_one, Units.val_one, inv_one]
  change (c ⟨0, hp.pos⟩ * ∏ i : {i : Fin p // i.1 ≠ 0}, c i.1) * _ = _; rw [hsc, one_mul]

private def splitPrefix {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) (n : ℕ) : G := ((List.ofFn δ).take n).prod
private def splitSuffix {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) (i : Fin p) : G := if i.1 = 0 then 1 else ((List.ofFn δ).drop i.1).prod
private lemma splitPrefix_zero {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) : splitPrefix δ 0 = 1 := rfl
private lemma splitPrefix_all {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) : splitPrefix δ p = splitNorm δ := by rw [splitPrefix, List.take_of_length_le (by simp)]; rfl
private lemma splitPrefix_succ {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) {n : ℕ} (hn : n < p) : splitPrefix δ (n + 1) = splitPrefix δ n * δ ⟨n, hn⟩ := by rw [splitPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hn), Option.toList_some, List.prod_append, List.prod_singleton, List.getElem_ofFn]; rfl
private lemma splitSuffix_step {p : ℕ} (hp : 0 < p) {G : Type*} [Monoid G] (δ : Fin p → G) {i : Fin p} (hi : i.1 ≠ 0) : splitSuffix δ i = δ i * splitSuffix δ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by
  have hi_lt : i.1 < p := i.2
  by_cases hlast : i.1 + 1 < p
  · have hdrop : (List.ofFn δ).drop i.1 = δ i :: (List.ofFn δ).drop (i.1 + 1) := by rw [← List.cons_getElem_drop_succ (h := by simp [hi_lt])]; simp
    simp [splitSuffix, hi, Nat.mod_eq_of_lt hlast, hdrop]
  · have heq : i.1 + 1 = p := by omega
    have hlen : ((List.ofFn δ).drop (i.1 + 1)).length = 0 := by simp [heq]
    have hdrop : (List.ofFn δ).drop i.1 = [δ i] := by rw [← List.cons_getElem_drop_succ (h := by simp [hi_lt]), List.eq_nil_of_length_eq_zero hlen]; simp
    simp [splitSuffix, hi, show (i.1 + 1) % p = 0 by rw [heq, Nat.mod_self], hdrop]

private def splitCentralizerEmb {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) : splitGL u →* (Fin p → splitGL u) where
  toFun g i := (splitPrefix δ i.1)⁻¹ * g * splitPrefix δ i.1
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp [mul_assoc]
private lemma splitCentralizerEmb_apply {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) (g : splitGL u) (i : Fin p) : splitCentralizerEmb δ g i = (splitPrefix δ i.1)⁻¹ * g * splitPrefix δ i.1 := rfl
private lemma splitCentralizerEmb_injective {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → splitGL u) : Function.Injective (splitCentralizerEmb δ) := fun _ _ h ↦ by have h0 := congrFun h ⟨0, hp⟩; simpa [splitCentralizerEmb_apply, splitPrefix_zero] using h0
private lemma split_trace_conj {u : New.FinPlace F} (A P : splitGL u) : (P⁻¹ * A * P).val.trace = A.val.trace := by rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
private lemma split_det_conj {u : New.FinPlace F} (A P : splitGL u) : (P⁻¹ * A * P).val.det = A.val.det := congrArg Units.val (show Matrix.GeneralLinearGroup.det (P⁻¹ * A * P) = Matrix.GeneralLinearGroup.det A by rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul])
private lemma split_mem_conj_iff {G : Type*} [Group G] {S : Subgroup G} {g x : G} : x ∈ ConjAct.toConjAct g • S ↔ g⁻¹ * x * g ∈ S := by
  have hinv : (ConjAct.toConjAct g)⁻¹ = ConjAct.toConjAct g⁻¹ := (map_inv ConjAct.toConjAct g).symm; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hinv, ConjAct.toConjAct_inv_smul]
private lemma split_conjAct_smul_self {G : Type*} [Group G] {H : Subgroup G} {h : G} (hh : h ∈ H) : ConjAct.toConjAct h • H = H := by
  ext x; simp only [split_mem_conj_iff]; exact ⟨fun hx ↦ by simpa [mul_assoc] using H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh), fun hx ↦ H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh⟩

private lemma splitTwistedCentralizer_eq_map {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → splitGL u) :
    splitTwistedCentralizer hp δ = (locCentralizer (splitNorm δ)).map (splitCentralizerEmb δ) := by
  refine le_antisymm ?_ ?_
  · intro h hh; have hcoord : ∀ i : Fin p, (h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i := fun i ↦ congrFun hh i
    have hind : ∀ n (hn : n < p), h ⟨n, hn⟩ = (splitPrefix δ n)⁻¹ * h ⟨0, hp⟩ * splitPrefix δ n := fun n hn ↦ by
      induction n with
      | zero => rw [splitPrefix_zero, inv_one, one_mul, mul_one]
      | succ n ih =>
        have hstep := hcoord ⟨n, Nat.lt_of_succ_lt hn⟩; dsimp only at hstep
        rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ from Fin.ext (Nat.mod_eq_of_lt hn)] at hstep
        have heq : h ⟨n + 1, hn⟩ = (δ ⟨n, Nat.lt_of_succ_lt hn⟩)⁻¹ * h ⟨n, Nat.lt_of_succ_lt hn⟩ * δ ⟨n, Nat.lt_of_succ_lt hn⟩ := by calc _ = (δ ⟨n, _⟩)⁻¹ * h ⟨n, _⟩ * ((h ⟨n, _⟩)⁻¹ * δ ⟨n, _⟩ * h ⟨n + 1, hn⟩) := by group
                                                                                                                                    _ = _ := by rw [hstep]
        rw [heq, ih (Nat.lt_of_succ_lt hn), splitPrefix_succ δ (Nat.lt_of_succ_lt hn)]; group
    have hlast := hcoord ⟨p - 1, Nat.sub_lt hp one_pos⟩; dsimp only at hlast
    rw [show (⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [show p - 1 + 1 = p by omega]), hind (p - 1) (Nat.sub_lt hp one_pos)] at hlast
    have hnorm : splitPrefix δ (p - 1) * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ = splitNorm δ := by rw [← splitPrefix_succ δ (Nat.sub_lt hp one_pos), show p - 1 + 1 = p by omega, splitPrefix_all]
    refine ⟨h ⟨0, hp⟩, ?_, funext fun i ↦ (hind i.1 i.2).symm⟩; change (h ⟨0, hp⟩)⁻¹ * splitNorm δ * h ⟨0, hp⟩ = splitNorm δ
    calc _ = splitPrefix δ (p - 1) * (((splitPrefix δ (p - 1))⁻¹ * h ⟨0, hp⟩ * splitPrefix δ (p - 1))⁻¹ * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ * h ⟨0, hp⟩) := by rw [← hnorm]; group
      _ = splitNorm δ := by rw [hlast, hnorm]
  · rintro _ ⟨h₀, hh₀, rfl⟩; refine funext fun i ↦ ?_; change (splitCentralizerEmb δ h₀ i)⁻¹ * δ i * splitCentralizerEmb δ h₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i
    by_cases hlast : i.1 + 1 < p
    · rw [show (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨i.1 + 1, hlast⟩ from Fin.ext (Nat.mod_eq_of_lt hlast), splitCentralizerEmb_apply, splitCentralizerEmb_apply, splitPrefix_succ δ i.2]; group
    · have heq : i.1 + 1 = p := by omega
      have hnorm : splitPrefix δ i.1 * δ i = splitNorm δ := by rw [← splitPrefix_succ δ i.2, heq, splitPrefix_all]
      rw [show (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [heq]), splitCentralizerEmb_apply, splitCentralizerEmb_apply, splitPrefix_zero, inv_one, one_mul, mul_one]
      calc _ = (splitPrefix δ i.1)⁻¹ * (h₀⁻¹ * (splitPrefix δ i.1 * δ i) * h₀) := by group
        _ = δ i := by rw [hnorm, hh₀, ← hnorm]; group

private lemma splitTwistedCompactModCenter_eq_map {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → splitGL u) :
    splitTwistedCompactModCenter hp δ = (locCompactModCenter (splitNorm δ)).map (splitCentralizerEmb δ) := by
  let f := splitCentralizerEmb δ
  have h1 : Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊓ splitTwistedCentralizer hp δ = (locCenter u ⊓ locCentralizer (splitNorm δ)).map f := by
    refine le_antisymm ?_ ?_
    · rintro h ⟨hz, hh⟩; rw [splitTwistedCentralizer_eq_map hp δ] at hh; obtain ⟨h₀, hh₀, rfl⟩ := hh
      exact ⟨h₀, ⟨(by simpa [f, splitCentralizerEmb_apply, splitPrefix_zero] using hz ⟨0, hp⟩ (Set.mem_univ _)), hh₀⟩, rfl⟩
    · rintro _ ⟨h₀, ⟨⟨z, rfl⟩, hh₀⟩, rfl⟩; refine ⟨fun i _ ↦ ⟨z, ?_⟩, (splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨_, hh₀, rfl⟩⟩
      change _ = f (splitSc u z) i; rw [splitCentralizerEmb_apply, ← Matrix.GeneralLinearGroup.scalar_commute z (splitPrefix δ i.1)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : Subgroup.closure {t ∈ splitTwistedCentralizer hp δ | ∀ i : Fin p, Valued.v (t i).val.trace ≤ 1 ∧ Valued.v (t i).val.det = 1} =
      (Subgroup.closure {t ∈ locCentralizer (splitNorm δ) | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}).map f := by
    rw [MonoidHom.map_closure]; congr 1; ext t; constructor
    · rintro ⟨ht, hbd⟩; rw [splitTwistedCentralizer_eq_map hp δ] at ht; obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact ⟨t₀, ⟨ht₀, (by simpa [f, splitCentralizerEmb_apply, splitPrefix_zero] using hbd ⟨0, hp⟩)⟩, rfl⟩
    · rintro ⟨t₀, ⟨ht₀, hbd⟩, rfl⟩; refine ⟨(splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨t₀, ht₀, rfl⟩, fun i ↦ ?_⟩
      change Valued.v ((splitPrefix δ i.1)⁻¹ * t₀ * splitPrefix δ i.1).val.trace ≤ 1 ∧ Valued.v ((splitPrefix δ i.1)⁻¹ * t₀ * splitPrefix δ i.1).val.det = 1
      rw [split_trace_conj, split_det_conj]; exact hbd
  rw [splitTwistedCompactModCenter, locCompactModCenter, Subgroup.map_sup, ← h1, ← h2]

private lemma split_conj_compactModCenter_eq {u : New.FinPlace F} {γ h : splitGL u} (hh : h ∈ locCentralizer γ) : ConjAct.toConjAct h • locCompactModCenter γ = locCompactModCenter γ := by
  have hle : ∀ g ∈ locCentralizer γ, locCompactModCenter γ ≤ (locCompactModCenter γ).comap (MulAut.conj g).toMonoidHom := fun g hg ↦ sup_le
    (by rintro t ⟨⟨z, rfl⟩, _⟩; change g * splitSc u z * g⁻¹ ∈ locCompactModCenter γ; rw [← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
        exact Subgroup.mem_sup_left ⟨⟨z, rfl⟩, by change (splitSc u z)⁻¹ * γ * splitSc u z = γ; rw [split_sc_inv_comm]; group⟩)
    ((Subgroup.closure_le _).mpr fun t ⟨ht, hbd⟩ ↦ by
      change g * t * g⁻¹ ∈ locCompactModCenter γ; refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨(locCentralizer γ).mul_mem ((locCentralizer γ).mul_mem hg ht) ((locCentralizer γ).inv_mem hg), ?_⟩)
      rw [show g * t * g⁻¹ = (g⁻¹)⁻¹ * t * g⁻¹ by rw [inv_inv], split_trace_conj, split_det_conj]; exact hbd)
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [split_mem_conj_iff] at hx; have hx' := hle h hh hx; change h * (h⁻¹ * x * h) * h⁻¹ ∈ locCompactModCenter γ at hx'; simpa [mul_assoc] using hx'
  · rw [split_mem_conj_iff]; exact hle h⁻¹ ((locCentralizer γ).inv_mem hh) hx

private def splitLift {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) (x₀ : splitGL u) : Fin p → splitGL u := fun i ↦ splitSuffix δ i * x₀

private lemma splitCentralizerEmb_mul_splitLift {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) {h₀ : splitGL u} (hh₀ : h₀ ∈ locCentralizer (splitNorm δ)) (x₀ : splitGL u) :
    splitCentralizerEmb δ h₀ * splitLift δ x₀ = splitLift δ (h₀ * x₀) := by
  refine funext fun i ↦ ?_; simp only [Pi.mul_apply, splitCentralizerEmb_apply, splitLift]; by_cases hi : i.1 = 0
  · simp [splitPrefix_zero, splitSuffix, hi]
  · have hcomm : h₀ * splitNorm δ = splitNorm δ * h₀ := by calc h₀ * splitNorm δ = h₀ * (h₀⁻¹ * splitNorm δ * h₀) := by rw [show h₀⁻¹ * splitNorm δ * h₀ = splitNorm δ from hh₀]
                                                                _ = splitNorm δ * h₀ := by group
    have hpq : splitPrefix δ i.1 * splitSuffix δ i = splitNorm δ := by simp [splitPrefix, splitSuffix, hi, splitNorm, ← List.prod_append, List.take_append_drop]
    calc _ = (splitPrefix δ i.1)⁻¹ * (h₀ * (splitPrefix δ i.1 * splitSuffix δ i)) * x₀ := by group
      _ = splitSuffix δ i * (h₀ * x₀) := by rw [hpq, hcomm, ← hpq]; group

private lemma splitLift_twisted_conj {u : New.FinPlace F} {p : ℕ} (hp : p.Prime) (δ : Fin p → splitGL u) (x₀ : splitGL u) (i : Fin p) :
    ((splitLift δ x₀)⁻¹ * δ * splitShift hp.pos (splitLift δ x₀)) i = if i.1 = 0 then x₀⁻¹ * splitNorm δ * x₀ else 1 := by
  simp only [Pi.mul_apply, Pi.inv_apply, splitShift, splitLift]; by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hp.pos⟩ := Fin.ext hi; subst hi0
    have hzero : δ ⟨0, hp.pos⟩ * splitSuffix δ ⟨(0 + 1) % p, Nat.mod_lt _ hp.pos⟩ = splitNorm δ := by
      have hdrop : List.ofFn δ = δ ⟨0, hp.pos⟩ :: (List.ofFn δ).drop 1 := by
        have h := List.cons_getElem_drop_succ (l := List.ofFn δ) (n := 0) (h := by simp [hp.pos]); simp only [List.drop_zero, List.getElem_ofFn] at h; exact h.symm
      rw [show splitSuffix δ ⟨(0 + 1) % p, Nat.mod_lt _ hp.pos⟩ = (List.ofFn δ).tail.prod by simp [splitSuffix, Nat.mod_eq_of_lt hp.one_lt, List.drop_one], splitNorm, hdrop, List.prod_cons, List.tail_cons]
    simp only [↓reduceIte, show splitSuffix δ ⟨0, hp.pos⟩ = 1 by simp [splitSuffix], one_mul]
    calc _ = x₀⁻¹ * (δ ⟨0, hp.pos⟩ * splitSuffix δ ⟨(0 + 1) % p, Nat.mod_lt _ hp.pos⟩) * x₀ := by group
      _ = x₀⁻¹ * splitNorm δ * x₀ := by rw [hzero]
  · simp only [hi, ↓reduceIte]; rw [splitSuffix_step hp.pos δ hi]; group

private abbrev splitZK {u : New.FinPlace F} (p : ℕ) (K_u : Subgroup (splitGL u)) : Subgroup (Fin p → splitGL u) := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K_u)
private abbrev splitQ {u : New.FinPlace F} {p : ℕ} (K_u : Subgroup (splitGL u)) (δ : Fin p → splitGL u) := DoubleCoset.Quotient (locCentralizer (splitNorm δ) : Set (splitGL u)) ((locCenter u ⊔ K_u : Subgroup (splitGL u)) : Set (splitGL u))
private abbrev splitQ' {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (K_u : Subgroup (splitGL u)) (δ : Fin p → splitGL u) := DoubleCoset.Quotient (splitTwistedCentralizer hp δ : Set (Fin p → splitGL u)) ((splitZK p K_u : Subgroup (Fin p → splitGL u)) : Set (Fin p → splitGL u))

private def splitLiftQuot {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (K_u : Subgroup (splitGL u)) (δ : Fin p → splitGL u) : splitQ K_u δ → splitQ' hp K_u δ :=
  Quotient.lift (fun x₀ ↦ DoubleCoset.mk (splitTwistedCentralizer hp δ) (splitZK p K_u) (splitLift δ x₀)) fun x₀ y₀ hxy ↦ by
    have hmem : y₀ ∈ DoubleCoset.doubleCoset x₀ (locCentralizer (splitNorm δ) : Set (splitGL u)) ((locCenter u ⊔ K_u : Subgroup (splitGL u)) : Set (splitGL u)) := by
      change DoubleCoset.doubleCoset x₀ _ _ = DoubleCoset.doubleCoset y₀ _ _ at hxy
      rw [hxy]; exact mem_doubleCoset.mpr ⟨1, (locCentralizer _).one_mem, 1, (locCenter u ⊔ K_u).one_mem, by simp⟩
    obtain ⟨h₀, hh₀, k₀, hk₀, rfl⟩ := mem_doubleCoset.mp hmem
    have hL : splitLift δ (h₀ * x₀ * k₀) = splitCentralizerEmb δ h₀ * splitLift δ x₀ * (fun _ ↦ k₀) := by rw [mul_assoc h₀ x₀, ← splitCentralizerEmb_mul_splitLift δ hh₀ (x₀ * k₀)]; refine funext fun i ↦ ?_; simp [splitLift, mul_assoc]
    have hk' : (fun _ : Fin p ↦ k₀) ∈ splitZK p K_u := by rw [splitZK, split_zk_pi_eq]; exact fun _ _ ↦ hk₀
    exact (DoubleCoset.eq (H := splitTwistedCentralizer hp δ) (K := splitZK p K_u)).mpr ⟨_, (splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨h₀, hh₀, rfl⟩, _, hk', hL⟩

private lemma splitLiftQuot_inj {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (K_u : Subgroup (splitGL u)) (δ : Fin p → splitGL u) : Function.Injective (splitLiftQuot hp K_u δ) := by
  rintro ⟨x₀⟩ ⟨y₀⟩ hxy; obtain ⟨h, hh, m, hm, heq⟩ := (DoubleCoset.eq (H := splitTwistedCentralizer hp δ) (K := splitZK p K_u)).mp hxy
  have h0 := congrFun heq ⟨0, hp⟩; have hL0 : ∀ g : splitGL u, splitLift δ g ⟨0, hp⟩ = g := fun g ↦ by simp [splitLift, splitSuffix]
  rw [hL0, Pi.mul_apply, Pi.mul_apply, hL0] at h0; rw [splitTwistedCentralizer_eq_map hp δ] at hh; obtain ⟨h₀, hh₀, rfl⟩ := hh
  rw [splitCentralizerEmb_apply, splitPrefix_zero, inv_one, one_mul, mul_one] at h0
  have hm0 : m ⟨0, hp⟩ ∈ locCenter u ⊔ K_u := by rw [splitZK, split_zk_pi_eq K_u] at hm; exact hm ⟨0, hp⟩ (Set.mem_univ _)
  apply Quotient.sound; change DoubleCoset.doubleCoset x₀ _ _ = DoubleCoset.doubleCoset y₀ _ _
  exact (DoubleCoset.doubleCoset_eq_of_mem (H := locCentralizer (splitNorm δ)) (K := locCenter u ⊔ K_u) (mem_doubleCoset.mpr ⟨h₀, hh₀, m ⟨0, hp⟩, hm0, h0⟩)).symm

/-- **Split place matching**: placing `φ₀` at coordinate `0` and `1_{K_u}` at coordinates `1 .. p-1`
matches `localOrbitalSum` of `φ₀` at `γ = splitNorm δ` identically (covers `S \ {v}` and `q₀`).
The hypothesis `hω_triv` (`z g₀ ∈ K_u g₀ K_u → ω_u z = 1`) is exactly well-definedness of
`localDoubleCosetTestFn ω_u K_u g₀`; it implies `ω_u z = 1` for scalar `z ∈ K_u`. -/
theorem split_local_orbital_matching {u : New.FinPlace F} {p : ℕ} (hp : p.Prime)
    (ω_u : (New.LocField u)ˣ →* ℂˣ) (K_u : Subgroup (GL (Fin 2) (New.LocField u)))
    (g₀ : GL (Fin 2) (New.LocField u))
    (hω_triv : ∀ z : (New.LocField u)ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * g₀ ∈
        (K_u : Set (GL (Fin 2) (New.LocField u))) * {g₀} *
          (K_u : Set (GL (Fin 2) (New.LocField u))) → ω_u z = 1)
    (δ : Fin p → GL (Fin 2) (New.LocField u))
    (hreg : (splitNorm δ).val.trace ^ 2 ≠ 4 * (splitNorm δ).val.det) :
    let Φ : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun g ↦
      localDoubleCosetTestFn ω_u K_u g₀ (g ⟨0, hp.pos⟩) *
        ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn ω_u K_u 1 (g i.1)
    splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ)
      (splitTwistedCompactModCenter hp.pos δ) (Subgroup.pi Set.univ fun _ : Fin p ↦ K_u) Φ δ =
    localOrbitalSum (locCentralizer (splitNorm δ)) (locCompactModCenter (splitNorm δ)) K_u
      (localDoubleCosetTestFn ω_u K_u g₀) (splitNorm δ) := by
  intro Φ; let _ := hreg
  have hZK'_eq : splitZK p K_u = Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ K_u) := split_zk_pi_eq K_u
  have hH'_eq := splitTwistedCentralizer_eq_map hp.pos δ; have hT₀'_eq := splitTwistedCompactModCenter_eq_map hp.pos δ
  have h_supp : ∀ q : splitQ' hp.pos K_u δ, ((((splitTwistedCompactModCenter hp.pos δ).relIndex (splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct q.out • splitZK p K_u)) : ℂ)⁻¹ *
        ((splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct q.out • splitZK p K_u)).relIndex (splitTwistedCompactModCenter hp.pos δ) : ℂ)) * Φ (q.out⁻¹ * δ * splitShift hp.pos q.out)) ≠ 0 → q ∈ Set.range (splitLiftQuot hp.pos K_u δ) := by
    intro q hne; have hΦ_ne := right_ne_zero_of_mul hne
    have hc : ∀ i : Fin p, i.1 ≠ 0 → (q.out i)⁻¹ * δ i * q.out ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ ∈ locCenter u ⊔ K_u := fun i hi ↦ by
      have hne0 : localDoubleCosetTestFn ω_u K_u 1 ((q.out⁻¹ * δ * splitShift hp.pos q.out) i) ≠ 0 := fun hz ↦ hΦ_ne (by dsimp only [Φ]; rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : {i : Fin p // i.1 ≠ 0})) hz, mul_zero])
      rw [localDoubleCosetTestFn] at hne0; split_ifs at hne0 with hex
      · obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := mem_doubleCoset.mp hex.choose_spec; rw [mul_one] at heq
        have hmul : (q.out⁻¹ * δ * splitShift hp.pos q.out) i = splitSc u hex.choose * (k₁ * k₂) := by calc _ = splitSc u hex.choose * ((splitSc u hex.choose)⁻¹ * (q.out⁻¹ * δ * splitShift hp.pos q.out) i) := by group
                                                                                                         _ = _ := by rw [heq]
        change (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ K_u; rw [hmul]; exact (locCenter u ⊔ K_u).mul_mem (Subgroup.mem_sup_left ⟨hex.choose, rfl⟩) (Subgroup.mem_sup_right (K_u.mul_mem hk₁ hk₂))
      · exact absurd rfl hne0
    let m : Fin p → splitGL u := fun i ↦ (splitLift δ (q.out ⟨0, hp.pos⟩) i)⁻¹ * q.out i
    have hm0 : m ⟨0, hp.pos⟩ = 1 := by change (splitSuffix δ ⟨0, hp.pos⟩ * q.out ⟨0, hp.pos⟩)⁻¹ * q.out ⟨0, hp.pos⟩ = 1; simp [splitSuffix]
    have hm_mem : ∀ d : ℕ, ∀ i : Fin p, p - i.1 ≤ d → m i ∈ locCenter u ⊔ K_u := fun d ↦ by
      induction d with
      | zero => intro i hi; omega
      | succ d ih =>
        intro i hi; by_cases hi0 : i.1 = 0
        · have hi0' : i = ⟨0, hp.pos⟩ := Fin.ext hi0; subst hi0'; rw [hm0]; exact (locCenter u ⊔ K_u).one_mem
        · let j : Fin p := ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
          have hj_mem : m j ∈ locCenter u ⊔ K_u := by
            by_cases hlast : i.1 + 1 < p
            · exact ih j (by change p - (i.1 + 1) % p ≤ d; rw [Nat.mod_eq_of_lt hlast]; omega)
            · rw [show j = ⟨0, hp.pos⟩ from Fin.ext (by change (i.1 + 1) % p = 0; rw [show i.1 + 1 = p by omega, Nat.mod_self]), hm0]; exact (locCenter u ⊔ K_u).one_mem
          have hrel : (m i)⁻¹ * m j = (q.out i)⁻¹ * δ i * q.out j := by dsimp only [m, j, splitLift]; rw [splitSuffix_step hp.pos δ hi0]; group
          rw [show m i = m j * ((q.out i)⁻¹ * δ i * q.out j)⁻¹ by rw [← hrel]; group]; exact (locCenter u ⊔ K_u).mul_mem hj_mem ((locCenter u ⊔ K_u).inv_mem (hc i hi0))
    have hm_ZK' : m ∈ splitZK p K_u := hZK'_eq ▸ fun i _ ↦ hm_mem p i (by omega)
    refine ⟨Quotient.mk'' (q.out ⟨0, hp.pos⟩), ?_⟩; have hq_eq : splitLift δ (q.out ⟨0, hp.pos⟩) * m = q.out := funext fun i ↦ by rw [Pi.mul_apply]; dsimp only [m]; group
    change DoubleCoset.mk (splitTwistedCentralizer hp.pos δ) (splitZK p K_u) (splitLift δ (q.out ⟨0, hp.pos⟩)) = q
    rw [(DoubleCoset.mk_mul_mem ⟨m, hm_ZK'⟩ (splitLift δ (q.out ⟨0, hp.pos⟩))).symm, hq_eq, DoubleCoset.out_eq' q]
  have h_match : ∀ q₀ : splitQ K_u δ,
      (((splitTwistedCompactModCenter hp.pos δ).relIndex (splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (splitLiftQuot hp.pos K_u δ q₀).out • splitZK p K_u)) : ℂ)⁻¹ *
        ((splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (splitLiftQuot hp.pos K_u δ q₀).out • splitZK p K_u)).relIndex (splitTwistedCompactModCenter hp.pos δ) : ℂ)) *
        Φ ((splitLiftQuot hp.pos K_u δ q₀).out⁻¹ * δ * splitShift hp.pos (splitLiftQuot hp.pos K_u δ q₀).out) =
      (((locCompactModCenter (splitNorm δ)).relIndex (locCentralizer (splitNorm δ) ⊓ (ConjAct.toConjAct q₀.out • (locCenter u ⊔ K_u))) : ℂ)⁻¹ *
        ((locCentralizer (splitNorm δ) ⊓ (ConjAct.toConjAct q₀.out • (locCenter u ⊔ K_u))).relIndex (locCompactModCenter (splitNorm δ)) : ℂ)) * localDoubleCosetTestFn ω_u K_u g₀ (q₀.out⁻¹ * splitNorm δ * q₀.out) := fun q₀ ↦ by
    set x₀ := q₀.out
    have hq_out : splitLiftQuot hp.pos K_u δ q₀ = DoubleCoset.mk (splitTwistedCentralizer hp.pos δ) (splitZK p K_u) (splitLift δ x₀) := by conv_lhs => rw [← Quotient.out_eq q₀]; dsimp only [splitLiftQuot]; exact Quotient.lift_mk _ _ _
    obtain ⟨h, hh, m, hm_ZK', hx_eq⟩ := DoubleCoset.mk_out_eq_mul (splitTwistedCentralizer hp.pos δ) (splitZK p K_u) (splitLift δ x₀); rw [hq_out, hx_eq]
    have hS_conj : splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (h * splitLift δ x₀ * m) • splitZK p K_u) = ConjAct.toConjAct h • (splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (splitLift δ x₀) • splitZK p K_u)) := by rw [map_mul, map_mul, mul_smul, mul_smul, split_conjAct_smul_self hm_ZK', Subgroup.smul_inf, split_conjAct_smul_self hh]
    have hS_lift : splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (splitLift δ x₀) • splitZK p K_u) = (locCentralizer (splitNorm δ) ⊓ (ConjAct.toConjAct x₀ • (locCenter u ⊔ K_u))).map (splitCentralizerEmb δ) := by
      refine le_antisymm ?_ ?_
      · rintro g ⟨hgH, hgZK⟩; rw [hH'_eq] at hgH; obtain ⟨h₀, hh₀, rfl⟩ := hgH; refine ⟨h₀, ⟨hh₀, ?_⟩, rfl⟩
        change splitCentralizerEmb δ h₀ ∈ ConjAct.toConjAct (splitLift δ x₀) • splitZK p K_u at hgZK; change h₀ ∈ ConjAct.toConjAct x₀ • (locCenter u ⊔ K_u); rw [split_mem_conj_iff] at hgZK ⊢
        have hconj0 : ((splitLift δ x₀)⁻¹ * splitCentralizerEmb δ h₀ * splitLift δ x₀) ⟨0, hp.pos⟩ = x₀⁻¹ * h₀ * x₀ := by simp [splitLift, splitSuffix, splitCentralizerEmb_apply, splitPrefix_zero]
        rw [hZK'_eq] at hgZK; simpa [hconj0] using hgZK ⟨0, hp.pos⟩ (Set.mem_univ _)
      · rintro _ ⟨h₀, ⟨hh₀, h₀ZK⟩, rfl⟩; refine ⟨hH'_eq ▸ ⟨h₀, hh₀, rfl⟩, ?_⟩
        change splitCentralizerEmb δ h₀ ∈ ConjAct.toConjAct (splitLift δ x₀) • splitZK p K_u; change h₀ ∈ ConjAct.toConjAct x₀ • (locCenter u ⊔ K_u) at h₀ZK; rw [split_mem_conj_iff] at h₀ZK ⊢; rw [hZK'_eq]; intro i _
        have hconj_i : ((splitLift δ x₀)⁻¹ * splitCentralizerEmb δ h₀ * splitLift δ x₀) i = x₀⁻¹ * h₀ * x₀ := by rw [mul_assoc, splitCentralizerEmb_mul_splitLift δ hh₀ x₀]; simp [splitLift]; group
        simpa [hconj_i] using h₀ZK
    rw [hH'_eq] at hh; obtain ⟨h₀, hh₀, rfl⟩ := hh
    have hT₀_conj : ConjAct.toConjAct (splitCentralizerEmb δ h₀) • splitTwistedCompactModCenter hp.pos δ = splitTwistedCompactModCenter hp.pos δ := by
      rw [hT₀'_eq]
      have hhom : ConjAct.toConjAct (splitCentralizerEmb δ h₀) • (locCompactModCenter (splitNorm δ)).map (splitCentralizerEmb δ) = (ConjAct.toConjAct h₀ • locCompactModCenter (splitNorm δ)).map (splitCentralizerEmb δ) := by
        ext g; simp only [split_mem_conj_iff, Subgroup.mem_map]; constructor
        · rintro ⟨t₀, ht₀, ht_eq⟩; exact ⟨h₀ * t₀ * h₀⁻¹, by simpa [mul_assoc] using ht₀, by simp [ht_eq, mul_assoc]⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨h₀⁻¹ * t * h₀, ht, by simp [mul_assoc]⟩
      rw [hhom, split_conj_compactModCenter_eq hh₀]
    have hconj_rel : ∀ A B : Subgroup (Fin p → splitGL u), (ConjAct.toConjAct (splitCentralizerEmb δ h₀) • A).relIndex (ConjAct.toConjAct (splitCentralizerEmb δ h₀) • B) = A.relIndex B := fun A B ↦ by simp only [Subgroup.pointwise_smul_def]; exact Subgroup.relIndex_map_map_of_injective A B (MulAction.injective _)
    have hidx : ∀ (A B : Subgroup (Fin p → splitGL u)) (A₀ B₀ : Subgroup (splitGL u)), A = ConjAct.toConjAct (splitCentralizerEmb δ h₀) • A₀.map (splitCentralizerEmb δ) → B = ConjAct.toConjAct (splitCentralizerEmb δ h₀) • B₀.map (splitCentralizerEmb δ) → A.relIndex B = A₀.relIndex B₀ := by rintro A B A₀ B₀ rfl rfl; rw [hconj_rel, Subgroup.relIndex_map_map_of_injective _ _ (splitCentralizerEmb_injective hp.pos δ)]
    have hT₀_eq : splitTwistedCompactModCenter hp.pos δ = ConjAct.toConjAct (splitCentralizerEmb δ h₀) • (locCompactModCenter (splitNorm δ)).map (splitCentralizerEmb δ) := by rw [← hT₀'_eq, hT₀_conj]
    have hS_eq : splitTwistedCentralizer hp.pos δ ⊓ (ConjAct.toConjAct (splitCentralizerEmb δ h₀ * splitLift δ x₀ * m) • splitZK p K_u) = ConjAct.toConjAct (splitCentralizerEmb δ h₀) • (locCentralizer (splitNorm δ) ⊓ (ConjAct.toConjAct x₀ • (locCenter u ⊔ K_u))).map (splitCentralizerEmb δ) := by rw [hS_conj, hS_lift]
    have hΦ_eq : Φ ((splitCentralizerEmb δ h₀ * splitLift δ x₀ * m)⁻¹ * δ * splitShift hp.pos (splitCentralizerEmb δ h₀ * splitLift δ x₀ * m)) = localDoubleCosetTestFn ω_u K_u g₀ (x₀⁻¹ * splitNorm δ * x₀) := by
      have hh_cent : (splitCentralizerEmb δ h₀)⁻¹ * δ * splitShift hp.pos (splitCentralizerEmb δ h₀) = δ := by change splitCentralizerEmb δ h₀ ∈ splitTwistedCentralizer hp.pos δ; rw [hH'_eq]; exact ⟨h₀, hh₀, rfl⟩
      have harg : (splitCentralizerEmb δ h₀ * splitLift δ x₀ * m)⁻¹ * δ * splitShift hp.pos (splitCentralizerEmb δ h₀ * splitLift δ x₀ * m) = m⁻¹ * ((splitLift δ x₀)⁻¹ * δ * splitShift hp.pos (splitLift δ x₀)) * splitShift hp.pos m := by
        refine funext fun i ↦ ?_; have hi := congrFun hh_cent i; simp only [mul_inv_rev, Pi.mul_apply, Pi.inv_apply, splitShift] at hi ⊢
        calc _ = (m i)⁻¹ * (splitLift δ x₀ i)⁻¹ * ((splitCentralizerEmb δ h₀ i)⁻¹ * δ i * splitCentralizerEmb δ h₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩) * splitLift δ x₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ * m ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by group
          _ = _ := by rw [hi]; group
      rw [harg]; dsimp only [Φ]; rw [split_Phi_twisted_conj hp ω_u K_u g₀ hω_triv hm_ZK', splitLift_twisted_conj hp δ x₀ ⟨0, hp.pos⟩]; simp only [↓reduceIte]
      have hprod1 : ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn ω_u K_u 1 (((splitLift δ x₀)⁻¹ * δ * splitShift hp.pos (splitLift δ x₀)) i.1) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [splitLift_twisted_conj hp δ x₀ i.1, i.2, split_testFn_one ω_u K_u g₀ hω_triv]
      rw [hprod1, mul_one]
    rw [hidx _ _ _ _ hT₀_eq hS_eq, hidx _ _ _ _ hS_eq hT₀_eq, hΦ_eq]
  rw [splitTwistedOrbitalSum, localOrbitalSum]; dsimp only; change (∑ᶠ x : splitQ' hp.pos K_u δ, _) = (∑ᶠ x : splitQ K_u δ, _)
  rw [← finsum_mem_univ (fun q : splitQ' hp.pos K_u δ ↦ _), finsum_mem_inter_support_eq' _ Set.univ (Set.range (splitLiftQuot hp.pos K_u δ)) fun q hq ↦ ⟨fun _ ↦ h_supp q hq, fun _ ↦ Set.mem_univ _⟩,
    finsum_mem_range (splitLiftQuot_inj hp.pos K_u δ)]; exact finsum_congr h_match

end SplitMatching

end Lib.HilbertGalois.BaseChange
