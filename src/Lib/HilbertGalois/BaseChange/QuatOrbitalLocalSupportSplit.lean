module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportComm
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportOrd

/-!
# Split-place twisted local orbital-sum support finiteness and commensurability

Proves `localSupportAux_splitTwisted_finite_and_commensurable` by lifting `locCentralizer` and
`locCompactModCenter` of `splitNorm δ` into `Fin p → GL₂(F_u)` and reducing to the ordinary
results in `QuatOrbitalLocalSupportComm` and `QuatOrbitalLocalSupportOrd`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportSplit

variable {F : Type} [Field F] [NumberField F]

private abbrev splitGL (u : New.FinPlace F) := GL (Fin 2) (New.LocField u)
private abbrev splitSc (u : New.FinPlace F) := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := New.LocField u)

private lemma splitSc_comm {u : New.FinPlace F} (z : (New.LocField u)ˣ) (g : splitGL u) : splitSc u z * g = g * splitSc u z :=
  Matrix.GeneralLinearGroup.scalar_commute z g
private lemma splitSc_inv_comm {u : New.FinPlace F} (z : (New.LocField u)ˣ) (g : splitGL u) : (splitSc u z)⁻¹ * g = g * (splitSc u z)⁻¹ := by
  rw [← (splitSc u).map_inv, splitSc_comm, (splitSc u).map_inv]
private lemma splitSc_conj_eq {u : New.FinPlace F} (z z₁ z₂ : (New.LocField u)ˣ) (k₁ A k₂ : splitGL u) :
    (splitSc u (z * z₁ * z₂⁻¹))⁻¹ * A = k₁ * ((splitSc u z)⁻¹ * ((splitSc u z₁ * k₁)⁻¹ * A * (splitSc u z₂ * k₂))) * k₂⁻¹ := by
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [← mul_assoc (splitSc u z)⁻¹ k₁⁻¹, splitSc_inv_comm z k₁⁻¹, mul_assoc k₁⁻¹, ← mul_assoc k₁ k₁⁻¹, mul_inv_cancel, one_mul,
    mul_inv_cancel, mul_one, ← splitSc_comm z₂ A, ← mul_assoc (splitSc u z₁)⁻¹ (splitSc u z₂), splitSc_inv_comm z₁ (splitSc u z₂),
    mul_assoc (splitSc u z₂), ← mul_assoc (splitSc u z)⁻¹ (splitSc u z₂), splitSc_inv_comm z (splitSc u z₂),
    mul_assoc (splitSc u z₂), ← mul_assoc (splitSc u z)⁻¹ (splitSc u z₁)⁻¹, splitSc_inv_comm z (splitSc u z₁)⁻¹, mul_assoc (splitSc u z₁)⁻¹]

private def splitPrefix {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) (n : ℕ) : G := ((List.ofFn δ).take n).prod
private lemma splitPrefix_zero {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) : splitPrefix δ 0 = 1 := rfl
private lemma splitPrefix_all {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) :
    splitPrefix δ p = splitNorm δ := by rw [splitPrefix, List.take_of_length_le (by simp)]; rfl
private lemma splitPrefix_succ {p : ℕ} {G : Type*} [Monoid G] (δ : Fin p → G) {n : ℕ} (hn : n < p) :
    splitPrefix δ (n + 1) = splitPrefix δ n * δ ⟨n, hn⟩ := by
  rw [splitPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hn), Option.toList_some, List.prod_append, List.prod_singleton, List.getElem_ofFn]; rfl

private def splitCentralizerEmb {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) : splitGL u →* (Fin p → splitGL u) where
  toFun g i := (splitPrefix δ i.1)⁻¹ * g * splitPrefix δ i.1
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp [mul_assoc]
private lemma splitCentralizerEmb_apply {u : New.FinPlace F} {p : ℕ} (δ : Fin p → splitGL u) (g : splitGL u) (i : Fin p) :
    splitCentralizerEmb δ g i = (splitPrefix δ i.1)⁻¹ * g * splitPrefix δ i.1 := rfl
private lemma splitCentralizerEmb_injective {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → splitGL u) :
    Function.Injective (splitCentralizerEmb δ) := fun _ _ h ↦ by simpa [splitCentralizerEmb_apply, splitPrefix_zero] using congrFun h ⟨0, hp⟩
private lemma split_trace_conj {u : New.FinPlace F} (A P : splitGL u) : (P⁻¹ * A * P).val.trace = A.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
private lemma split_det_conj {u : New.FinPlace F} (A P : splitGL u) : (P⁻¹ * A * P).val.det = A.val.det :=
  congrArg Units.val (show Matrix.GeneralLinearGroup.det (P⁻¹ * A * P) = Matrix.GeneralLinearGroup.det A by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul])
private lemma split_mem_conj_iff {G : Type*} [Group G] {S : Subgroup G} {g x : G} : x ∈ ConjAct.toConjAct g • S ↔ g⁻¹ * x * g ∈ S := by
  have hinv : (ConjAct.toConjAct g)⁻¹ = ConjAct.toConjAct g⁻¹ := (map_inv ConjAct.toConjAct g).symm
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hinv, ConjAct.toConjAct_inv_smul]

private lemma split_zk_pi_eq {u : New.FinPlace F} {p : ℕ} (K : Subgroup (splitGL u)) :
    Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K) =
      Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ K) := by
  refine le_antisymm (sup_le (fun _ hf _ hi ↦ Subgroup.mem_sup_left (hf _ hi)) (fun _ hf _ hi ↦ Subgroup.mem_sup_right (hf _ hi))) fun m hm ↦ ?_
  choose z k hk hm_eq using fun i ↦ mem_locCenter_sup_iff.mp (hm i (Set.mem_univ i))
  rw [show m = (fun i ↦ splitSc u (z i)) * k from funext hm_eq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left fun i _ ↦ ⟨z i, rfl⟩) (Subgroup.mem_sup_right fun i _ ↦ hk i)

private lemma splitTwistedCentralizer_eq_map {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → splitGL u) :
    splitTwistedCentralizer hp δ = (locCentralizer (splitNorm δ)).map (splitCentralizerEmb δ) := by
  refine le_antisymm ?_ ?_
  · intro h hh
    have hcoord : ∀ i : Fin p, (h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i := fun i ↦ congrFun hh i
    have hind : ∀ n (hn : n < p), h ⟨n, hn⟩ = (splitPrefix δ n)⁻¹ * h ⟨0, hp⟩ * splitPrefix δ n := fun n hn ↦ by
      induction n with
      | zero => rw [splitPrefix_zero, inv_one, one_mul, mul_one]
      | succ n ih =>
        have hstep := hcoord ⟨n, Nat.lt_of_succ_lt hn⟩; dsimp only at hstep
        rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ from Fin.ext (Nat.mod_eq_of_lt hn)] at hstep
        have heq : h ⟨n + 1, hn⟩ = (δ ⟨n, Nat.lt_of_succ_lt hn⟩)⁻¹ * h ⟨n, Nat.lt_of_succ_lt hn⟩ * δ ⟨n, Nat.lt_of_succ_lt hn⟩ := by
          calc _ = (δ ⟨n, _⟩)⁻¹ * h ⟨n, _⟩ * ((h ⟨n, _⟩)⁻¹ * δ ⟨n, _⟩ * h ⟨n + 1, hn⟩) := by group
            _ = _ := by rw [hstep]
        rw [heq, ih (Nat.lt_of_succ_lt hn), splitPrefix_succ δ (Nat.lt_of_succ_lt hn)]; group
    have hlast := hcoord ⟨p - 1, Nat.sub_lt hp one_pos⟩; dsimp only at hlast
    rw [show (⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [show p - 1 + 1 = p by omega]),
      hind (p - 1) (Nat.sub_lt hp one_pos)] at hlast
    have hnorm : splitPrefix δ (p - 1) * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ = splitNorm δ := by
      rw [← splitPrefix_succ δ (Nat.sub_lt hp one_pos), show p - 1 + 1 = p by omega, splitPrefix_all]
    refine ⟨h ⟨0, hp⟩, ?_, funext fun i ↦ (hind i.1 i.2).symm⟩
    change (h ⟨0, hp⟩)⁻¹ * splitNorm δ * h ⟨0, hp⟩ = splitNorm δ
    calc _ = splitPrefix δ (p - 1) * (((splitPrefix δ (p - 1))⁻¹ * h ⟨0, hp⟩ * splitPrefix δ (p - 1))⁻¹ * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ * h ⟨0, hp⟩) := by rw [← hnorm]; group
      _ = splitNorm δ := by rw [hlast, hnorm]
  · rintro _ ⟨h₀, hh₀, rfl⟩; refine funext fun i ↦ ?_
    change (splitCentralizerEmb δ h₀ i)⁻¹ * δ i * splitCentralizerEmb δ h₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i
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
      refine ⟨h₀, ⟨?_, hh₀⟩, rfl⟩; simpa [f, splitCentralizerEmb_apply, splitPrefix_zero] using hz ⟨0, hp⟩ (Set.mem_univ _)
    · rintro _ ⟨h₀, ⟨⟨z, rfl⟩, hh₀⟩, rfl⟩; refine ⟨fun i _ ↦ ⟨z, ?_⟩, (splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨_, hh₀, rfl⟩⟩
      change _ = f (splitSc u z) i; rw [splitCentralizerEmb_apply, ← splitSc_comm z (splitPrefix δ i.1)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : Subgroup.closure {t ∈ splitTwistedCentralizer hp δ | ∀ i : Fin p, Valued.v (t i).val.trace ≤ 1 ∧ Valued.v (t i).val.det = 1} =
      (Subgroup.closure {t ∈ locCentralizer (splitNorm δ) | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}).map f := by
    rw [MonoidHom.map_closure]; congr 1; ext t; constructor
    · rintro ⟨ht, hbd⟩; rw [splitTwistedCentralizer_eq_map hp δ] at ht; obtain ⟨t₀, ht₀, rfl⟩ := ht
      refine ⟨t₀, ⟨ht₀, ?_⟩, rfl⟩; simpa [f, splitCentralizerEmb_apply, splitPrefix_zero] using hbd ⟨0, hp⟩
    · rintro ⟨t₀, ⟨ht₀, hbd⟩, rfl⟩; refine ⟨(splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨t₀, ht₀, rfl⟩, fun i ↦ ?_⟩
      change Valued.v ((splitPrefix δ i.1)⁻¹ * t₀ * splitPrefix δ i.1).val.trace ≤ 1 ∧ Valued.v ((splitPrefix δ i.1)⁻¹ * t₀ * splitPrefix δ i.1).val.det = 1
      rw [split_trace_conj, split_det_conj]; exact hbd
  rw [splitTwistedCompactModCenter, locCompactModCenter, Subgroup.map_sup, ← h1, ← h2]

private lemma splitNorm_twisted_conj {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ x : Fin p → splitGL u) :
    splitNorm (x⁻¹ * δ * splitShift hp x) = (x ⟨0, hp⟩)⁻¹ * splitNorm δ * x ⟨0, hp⟩ := by
  let m := x⁻¹ * δ * splitShift hp x
  have hind : ∀ n (hn : n < p), splitPrefix m n = (x ⟨0, hp⟩)⁻¹ * splitPrefix δ n * x ⟨n, hn⟩ := fun n hn ↦ by
    induction n with
    | zero => rw [splitPrefix_zero, splitPrefix_zero, mul_one, inv_mul_cancel]
    | succ n ih =>
      rw [splitPrefix_succ m (Nat.lt_of_succ_lt hn), ih (Nat.lt_of_succ_lt hn), splitPrefix_succ δ (Nat.lt_of_succ_lt hn)]
      have hm : m ⟨n, Nat.lt_of_succ_lt hn⟩ = (x ⟨n, Nat.lt_of_succ_lt hn⟩)⁻¹ * δ ⟨n, Nat.lt_of_succ_lt hn⟩ * x ⟨n + 1, hn⟩ := by
        change (x ⟨n, _⟩)⁻¹ * δ ⟨n, _⟩ * x ⟨(n + 1) % p, Nat.mod_lt _ hp⟩ = _
        rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ from Fin.ext (Nat.mod_eq_of_lt hn)]
      rw [hm]; group
  have hm_p : splitNorm m = splitPrefix m (p - 1) * m ⟨p - 1, Nat.sub_lt hp one_pos⟩ := by
    rw [← splitPrefix_succ m (Nat.sub_lt hp one_pos), show p - 1 + 1 = p by omega, splitPrefix_all]
  have hδ_p : splitNorm δ = splitPrefix δ (p - 1) * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ := by
    rw [← splitPrefix_succ δ (Nat.sub_lt hp one_pos), show p - 1 + 1 = p by omega, splitPrefix_all]
  have hlast : m ⟨p - 1, Nat.sub_lt hp one_pos⟩ = (x ⟨p - 1, Nat.sub_lt hp one_pos⟩)⁻¹ * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ * x ⟨0, hp⟩ := by
    change (x ⟨p - 1, _⟩)⁻¹ * δ ⟨p - 1, _⟩ * x ⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ = _
    rw [show (⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [show p - 1 + 1 = p by omega])]
  rw [hm_p, hδ_p, hind (p - 1) (Nat.sub_lt hp one_pos), hlast]; group

private lemma splitNorm_continuous {u : New.FinPlace F} {p : ℕ} : Continuous (splitNorm : (Fin p → splitGL u) → splitGL u) := by
  have hc : ∀ n ≤ p, Continuous (fun g : Fin p → splitGL u ↦ splitPrefix g n) := fun n ↦ by
    induction n with
    | zero => intro _; simpa only [splitPrefix_zero] using continuous_const
    | succ n ih =>
      intro hn; rw [show (fun g : Fin p → splitGL u ↦ splitPrefix g (n + 1)) = fun g ↦ splitPrefix g n * g ⟨n, hn⟩ from funext fun g ↦ splitPrefix_succ g hn]
      exact (ih (Nat.le_of_succ_le hn)).mul (continuous_apply _)
  simpa only [splitPrefix_all] using hc p le_rfl

private lemma doubleCoset_mul_K_mem {G : Type*} [Group G] {K : Subgroup G} {g k₁ k₂ x : G}
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (hx : x ∈ (K : Set G) * {g} * (K : Set G)) : k₁ * x * k₂ ∈ (K : Set G) * {g} * (K : Set G) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  exact mem_doubleCoset.mpr ⟨k₁ * a, K.mul_mem hk₁ ha, b * k₂, K.mul_mem hb hk₂, by group⟩

private lemma split_hsupp_inv {u : New.FinPlace F} {p : ℕ} (hp : 0 < p)
    (δ : Fin p → splitGL u) (K : Subgroup (splitGL u)) (g₀ : Fin p → splitGL u)
    {y y' : Fin p → splitGL u}
    (hyy' : DoubleCoset.mk (splitTwistedCentralizer hp δ)
        (Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K)) y =
      DoubleCoset.mk (splitTwistedCentralizer hp δ)
        (Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K)) y')
    (hy : ∀ i : Fin p, ∃ z : (New.LocField u)ˣ,
      (splitSc u z)⁻¹ * ((y⁻¹ * δ * splitShift hp y) i) ∈ (K : Set (splitGL u)) * {g₀ i} * (K : Set (splitGL u))) :
    ∀ i : Fin p, ∃ z : (New.LocField u)ˣ,
      (splitSc u z)⁻¹ * ((y'⁻¹ * δ * splitShift hp y') i) ∈ (K : Set (splitGL u)) * {g₀ i} * (K : Set (splitGL u)) := by
  intro i
  obtain ⟨h, hh, m, hm, rfl⟩ := (DoubleCoset.eq (H := splitTwistedCentralizer hp δ)
    (K := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K))).mp hyy'.symm
  rw [split_zk_pi_eq] at hm
  obtain ⟨z₁, k₁, hk₁, hm₁⟩ := mem_locCenter_sup_iff.mp (hm i (Set.mem_univ i))
  obtain ⟨z₂, k₂, hk₂, hm₂⟩ := mem_locCenter_sup_iff.mp (hm ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ (Set.mem_univ _))
  obtain ⟨z, hz⟩ := hy i
  have hcent : (h⁻¹ * δ * splitShift hp h) i = δ i := congrFun hh i
  have hcoord : ((h * y' * m)⁻¹ * δ * splitShift hp (h * y' * m)) i =
      (m i)⁻¹ * ((y'⁻¹ * δ * splitShift hp y') i) * m ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by
    simp only [Pi.mul_apply, Pi.inv_apply, splitShift] at hcent ⊢
    calc _ = (m i)⁻¹ * (y' i)⁻¹ * ((h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) *
          y' ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ * m ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by group
      _ = _ := by rw [hcent]; group
  refine ⟨z * z₁ * z₂⁻¹, ?_⟩
  rw [splitSc_conj_eq z z₁ z₂ k₁ ((y'⁻¹ * δ * splitShift hp y') i) k₂, ← hm₁, ← hm₂, ← hcoord]
  exact doubleCoset_mul_K_mem hk₁ (K.inv_mem hk₂) hz

private lemma splitSc_cancel_conj {u : New.FinPlace F} (w : (New.LocField u)ˣ) (k s : splitGL u) :
    (splitSc u w)⁻¹ * (k⁻¹ * (splitSc u w * s) * k) = k⁻¹ * s * k := by
  simp only [mul_assoc]
  rw [← mul_assoc (splitSc u w)⁻¹ k⁻¹, splitSc_inv_comm w k⁻¹, mul_assoc k⁻¹,
    ← mul_assoc (splitSc u w)⁻¹, inv_mul_cancel, one_mul, ← mul_assoc]

private lemma split_conj_norm_coset {u : New.FinPlace F} (γ h₀ a : splitGL u)
    (hh₀ : h₀ ∈ locCentralizer γ) (z₀ : (New.LocField u)ˣ) (k₀' : splitGL u) :
    (h₀ * a * (splitSc u z₀ * k₀'))⁻¹ * γ * (h₀ * a * (splitSc u z₀ * k₀')) =
      k₀'⁻¹ * (a⁻¹ * γ * a) * k₀' := by
  have hcent : h₀⁻¹ * γ * h₀ = γ := hh₀
  calc _ = k₀'⁻¹ * (splitSc u z₀)⁻¹ * a⁻¹ * (h₀⁻¹ * γ * h₀) * a * (splitSc u z₀ * k₀') := by group
    _ = (splitSc u z₀)⁻¹ * k₀'⁻¹ * (a⁻¹ * γ * a) * splitSc u z₀ * k₀' := by
        rw [hcent, (splitSc_inv_comm z₀ k₀'⁻¹).symm]; group
    _ = _ := by
        rw [mul_assoc ((splitSc u z₀)⁻¹ * k₀'⁻¹), ← splitSc_comm z₀ (a⁻¹ * γ * a),
          splitSc_inv_comm z₀ k₀'⁻¹]; group

private lemma split_norm_doubleCoset_mem {u : New.FinPlace F} {p : ℕ} (hp : 0 < p)
    (δ : Fin p → splitGL u) (K : Subgroup (splitGL u)) (g₀ : Fin p → splitGL u)
    (F₀ : Finset (splitGL u))
    (hF₀ : splitNorm '' Set.univ.pi (fun i ↦ (K : Set (splitGL u)) * {g₀ i} * (K : Set (splitGL u))) ⊆
      ⋃ h ∈ F₀, (K : Set (splitGL u)) * {h} * (K : Set (splitGL u)))
    (y : Fin p → splitGL u)
    (hy : ∀ i : Fin p, ∃ z : (New.LocField u)ˣ,
      (splitSc u z)⁻¹ * ((y⁻¹ * δ * splitShift hp y) i) ∈ (K : Set (splitGL u)) * {g₀ i} * (K : Set (splitGL u))) :
    ∃ h ∈ F₀, ∃ z : (New.LocField u)ˣ,
      (splitSc u z)⁻¹ * ((DoubleCoset.mk (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (y ⟨0, hp⟩)).out⁻¹ *
        splitNorm δ * (DoubleCoset.mk (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (y ⟨0, hp⟩)).out) ∈
        (K : Set (splitGL u)) * {h} * (K : Set (splitGL u)) := by
  let m := y⁻¹ * δ * splitShift hp y
  choose zf hzf using hy
  let c : Fin p → splitGL u := fun i ↦ (splitSc u (zf i))⁻¹ * m i
  have hprod : ∀ n ≤ p, ∃ w : (New.LocField u)ˣ, splitPrefix m n = splitSc u w * splitPrefix c n := fun n ↦ by
    induction n with
    | zero => intro _; exact ⟨1, by simp [splitPrefix_zero]⟩
    | succ n ih =>
      intro hn; obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hn); refine ⟨w * zf ⟨n, hn⟩, ?_⟩
      rw [splitPrefix_succ m hn, splitPrefix_succ c hn, hw, show m ⟨n, hn⟩ = splitSc u (zf ⟨n, hn⟩) * c ⟨n, hn⟩ by simp [c],
        map_mul, mul_assoc (splitSc u w), ← mul_assoc (splitPrefix c n), ← splitSc_comm (zf ⟨n, hn⟩) (splitPrefix c n)]; group
  obtain ⟨w, hw⟩ := hprod p le_rfl
  rw [splitPrefix_all m, splitPrefix_all c, splitNorm_twisted_conj hp δ y] at hw
  obtain ⟨h, hhF, hsh⟩ := Set.mem_iUnion₂.mp (hF₀ ⟨c, fun i _ ↦ hzf i, rfl⟩)
  obtain ⟨h₀, hh₀, k₀, hk₀, hq₀_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (y ⟨0, hp⟩)
  obtain ⟨z₀, k₀', hk₀', rfl⟩ := mem_locCenter_sup_iff.mp hk₀
  refine ⟨h, hhF, w, ?_⟩
  rw [hq₀_eq, split_conj_norm_coset (splitNorm δ) h₀ (y ⟨0, hp⟩) hh₀ z₀ k₀', hw, splitSc_cancel_conj]
  exact doubleCoset_mul_K_mem (K.inv_mem hk₀') hk₀' hsh

/-- Split-place twisted analogue of `localOrbitalSum_support_finite_and_commensurable`. -/
theorem localSupportAux_splitTwisted_finite_and_commensurable {u : New.FinPlace F} {p : ℕ}
    (hp : 0 < p) (δ : Fin p → GL (Fin 2) (New.LocField u))
    (hreg : (splitNorm δ).val.trace ^ 2 ≠ 4 * (splitNorm δ).val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : Fin p → GL (Fin 2) (New.LocField u)) :
    let G := GL (Fin 2) (New.LocField u)
    let ZK : Subgroup (Fin p → G) := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔
      Subgroup.pi Set.univ (fun _ : Fin p ↦ K)
    {x : DoubleCoset.Quotient (splitTwistedCentralizer hp δ : Set (Fin p → G))
        (ZK : Set (Fin p → G)) |
      ∀ i : Fin p, ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            ((x.out⁻¹ * δ * splitShift hp x.out) i) ∈
          (K : Set G) * {g₀ i} * (K : Set G)}.Finite ∧
    ∀ x : Fin p → G,
      let S_x := splitTwistedCentralizer hp δ ⊓ (ConjAct.toConjAct x • ZK)
      0 < (splitTwistedCompactModCenter hp δ).relIndex S_x ∧
      0 < S_x.relIndex (splitTwistedCompactModCenter hp δ) := by
  intro G ZK
  have hZK_eq : ZK = Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ K) := split_zk_pi_eq K
  constructor
  · let C : Fin p → Set G := fun i ↦ (K : Set G) * {g₀ i} * (K : Set G)
    let S : Set G := splitNorm '' (Set.univ.pi C)
    have hC_comp : ∀ i, IsCompact (C i) := fun i ↦ (hK_comp.mul isCompact_singleton).mul hK_comp
    have hS_comp : IsCompact S := (isCompact_univ_pi fun i ↦ hC_comp i).image splitNorm_continuous
    obtain ⟨F₀, hF₀⟩ := hS_comp.elim_finite_subcover (fun h : G ↦ (K : Set G) * {h} * (K : Set G))
      (fun _ ↦ hK_open.mul_right.mul_right) fun h _ ↦ Set.mem_iUnion.mpr ⟨h, mem_doubleCoset.mpr ⟨1, K.one_mem, 1, K.one_mem, by simp⟩⟩
    let Q₀ : Set (DoubleCoset.Quotient (locCentralizer (splitNorm δ) : Set G)
        ((locCenter u ⊔ K : Subgroup G) : Set G)) :=
      ⋃ h ∈ F₀, {q₀ | ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (q₀.out⁻¹ * splitNorm δ * q₀.out) ∈
          (K : Set G) * {h} * (K : Set G)}
    have hQ₀_fin : Q₀.Finite := F₀.finite_toSet.biUnion fun h _ ↦
      localSupportAux_orbital_support_finite (splitNorm δ) hreg K hK_open hK_comp h
    have hq₀ : ∀ q : DoubleCoset.Quotient (splitTwistedCentralizer hp δ : Set (Fin p → G)) (ZK : Set (Fin p → G)),
        (∀ i : Fin p, ∃ z : (New.LocField u)ˣ, (splitSc u z)⁻¹ * ((q.out⁻¹ * δ * splitShift hp q.out) i) ∈ C i) →
        DoubleCoset.mk (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (q.out ⟨0, hp⟩) ∈ Q₀ := fun q hq ↦ by
      obtain ⟨h, hhF, z, hz⟩ := split_norm_doubleCoset_mem hp δ K g₀ F₀ hF₀ q.out hq
      exact Set.mem_iUnion₂.mpr ⟨h, hhF, z, hz⟩
    have hcover : ∀ (i : Fin p) (A : {s : Set G // s.Finite}), ∃ F' : Finset G,
        (fun y : G ↦ (δ i)⁻¹ * y) '' (A.1 * C i) ⊆ ⋃ b ∈ F', ({b} : Set G) * (K : Set G) := fun i A ↦
      ((A.2.isCompact.mul (hC_comp i)).image (continuous_const.mul continuous_id)).elim_finite_subcover
        (fun b : G ↦ ({b} : Set G) * (K : Set G)) (fun _ ↦ hK_open.mul_left)
        fun b _ ↦ Set.mem_iUnion.mpr ⟨b, by simp⟩
    let F : ℕ → {s : Set G // s.Finite} := Nat.rec ⟨Quotient.out '' Q₀, hQ₀_fin.image _⟩ fun n Fn ↦
      if hn : n + 1 < p then ⟨((hcover ⟨n, Nat.lt_of_succ_lt hn⟩ Fn).choose : Set G), Finset.finite_toSet _⟩ else ⟨∅, Set.finite_empty⟩
    have hind : ∀ n (hn : n < p), ∀ q : DoubleCoset.Quotient (splitTwistedCentralizer hp δ : Set (Fin p → G)) (ZK : Set (Fin p → G)),
        (∀ i : Fin p, ∃ z : (New.LocField u)ˣ, (splitSc u z)⁻¹ * ((q.out⁻¹ * δ * splitShift hp q.out) i) ∈ C i) →
        ∃ x : Fin p → G, DoubleCoset.mk (splitTwistedCentralizer hp δ) ZK x = q ∧ ∀ j ≤ n, ∀ hj : j < p, x ⟨j, hj⟩ ∈ (F j).1 := fun n ↦ by
      induction n with
      | zero =>
        intro _ q hq; have hq₀_mem := hq₀ q hq
        set q₀ := DoubleCoset.mk (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (q.out ⟨0, hp⟩)
        obtain ⟨h₀, hh₀, k₀, hk₀, hq₀_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer (splitNorm δ)) (locCenter u ⊔ K) (q.out ⟨0, hp⟩)
        let m : Fin p → G := fun i ↦ if i.1 = 0 then k₀ else 1
        have hm : m ∈ ZK := hZK_eq ▸ fun i _ ↦ by dsimp only [m]; split_ifs <;> [exact hk₀; exact (locCenter u ⊔ K).one_mem]
        let x : Fin p → G := splitCentralizerEmb δ h₀ * q.out * m
        refine ⟨x, ((DoubleCoset.eq (H := splitTwistedCentralizer hp δ) (K := ZK)).mpr
          ⟨(splitCentralizerEmb δ h₀)⁻¹, (splitTwistedCentralizer hp δ).inv_mem ((splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨h₀, hh₀, rfl⟩),
            m⁻¹, ZK.inv_mem hm, by dsimp only [x]; group⟩).trans (DoubleCoset.out_eq' q),
          fun j hj hj_lt ↦ ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; rw [show x ⟨0, hj_lt⟩ = q₀.out by simpa [x, splitCentralizerEmb_apply, splitPrefix_zero, m] using hq₀_eq.symm]
        exact ⟨q₀, hq₀_mem, rfl⟩
      | succ n ih =>
        intro hn q hq; obtain ⟨x, hxq, hxF⟩ := ih (Nat.lt_of_succ_lt hn) q hq
        have hx_supp := split_hsupp_inv hp δ K g₀ ((DoubleCoset.out_eq' q).trans hxq.symm) hq
        let n_fin : Fin p := ⟨n, Nat.lt_of_succ_lt hn⟩
        obtain ⟨z, hz⟩ := hx_supp n_fin
        have hstep_mem : x ⟨n + 1, hn⟩ * (splitSc u z)⁻¹ ∈ (fun y : G ↦ (δ n_fin)⁻¹ * y) '' ((F n).1 * C n_fin) := by
          refine ⟨x n_fin * ((splitSc u z)⁻¹ * ((x⁻¹ * δ * splitShift hp x) n_fin)), Set.mul_mem_mul (hxF n le_rfl (Nat.lt_of_succ_lt hn)) hz, ?_⟩
          change (δ n_fin)⁻¹ * (x n_fin * ((splitSc u z)⁻¹ * ((x n_fin)⁻¹ * δ n_fin * x ⟨(n + 1) % p, Nat.mod_lt _ hp⟩))) = _
          rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ from Fin.ext (Nat.mod_eq_of_lt hn),
            splitSc_inv_comm z]; group
        have hcov_spec := (hcover n_fin (F n)).choose_spec
        have hFn1 : (F (n + 1)).1 = ((hcover n_fin (F n)).choose : Set G) := by simp [F, hn]
        obtain ⟨b, hbF, hmem_bK⟩ := Set.mem_iUnion₂.mp (hcov_spec hstep_mem)
        obtain ⟨b', hb', k', hk', heq⟩ := Set.mem_mul.mp hmem_bK; rw [Set.mem_singleton_iff] at hb'; rw [hb'] at heq
        let m' : Fin p → G := fun i ↦ if i.1 = n + 1 then (k' * splitSc u z)⁻¹ else 1
        have hm' : m' ∈ ZK := hZK_eq ▸ fun i _ ↦ by
          dsimp only [m']; split_ifs
          · exact (locCenter u ⊔ K).inv_mem (Subgroup.mul_mem _ (Subgroup.mem_sup_right hk') (Subgroup.mem_sup_left ⟨z, rfl⟩))
          · exact (locCenter u ⊔ K).one_mem
        refine ⟨x * m', (DoubleCoset.mk_mul_mem ⟨m', hm'⟩ x).trans hxq, fun j hj hj_lt ↦ ?_⟩
        by_cases hjn : j = n + 1
        · subst hjn; have hxm : (x * m') ⟨n + 1, hj_lt⟩ = b := by
            simp only [Pi.mul_apply, m', ↓reduceIte]
            rw [show x ⟨n + 1, hj_lt⟩ = (b * k') * splitSc u z by
              calc x ⟨n + 1, hj_lt⟩ = (x ⟨n + 1, hj_lt⟩ * (splitSc u z)⁻¹) * splitSc u z := by group
                _ = _ := by rw [← heq]]; group
          rw [hxm, hFn1]; exact hbF
        · have hm'_one : m' ⟨j, hj_lt⟩ = 1 := by simp [m', hjn]
          change x ⟨j, hj_lt⟩ * m' ⟨j, hj_lt⟩ ∈ (F j).1; rw [hm'_one, mul_one]; exact hxF j (by omega) hj_lt
    refine ((Set.Finite.pi' fun i : Fin p ↦ (F i.1).2).image (DoubleCoset.mk (splitTwistedCentralizer hp δ) ZK)).subset fun q hq ↦ ?_
    obtain ⟨x, hxq, hxF⟩ := hind (p - 1) (Nat.sub_lt hp one_pos) q hq
    exact ⟨x, fun i ↦ hxF i.1 (by omega) i.2, hxq⟩
  · intro x S_x
    let T₀ := locCompactModCenter (splitNorm δ)
    let S_i : Fin p → Subgroup G := fun i ↦ locCentralizer (splitNorm δ) ⊓ (ConjAct.toConjAct (splitPrefix δ i.1 * x i) • (locCenter u ⊔ K))
    let S' : Subgroup G := ⨅ i : Fin p, S_i i
    have hS_x_eq : S_x = S'.map (splitCentralizerEmb δ) := by
      refine le_antisymm ?_ ?_
      · rintro g ⟨hgH, hgZK⟩; rw [splitTwistedCentralizer_eq_map hp δ] at hgH
        obtain ⟨h₀, hh₀, rfl⟩ := hgH; refine ⟨h₀, Subgroup.mem_iInf.mpr fun i ↦ ⟨hh₀, ?_⟩, rfl⟩
        change splitCentralizerEmb δ h₀ ∈ ConjAct.toConjAct x • ZK at hgZK
        change h₀ ∈ ConjAct.toConjAct (splitPrefix δ i.1 * x i) • (locCenter u ⊔ K)
        rw [split_mem_conj_iff, hZK_eq] at hgZK; rw [split_mem_conj_iff]
        simpa [splitCentralizerEmb_apply, mul_assoc] using hgZK i (Set.mem_univ i)
      · rintro _ ⟨h₀, hh₀, rfl⟩
        refine ⟨(splitTwistedCentralizer_eq_map hp δ).symm ▸ ⟨h₀, (Subgroup.mem_iInf.mp hh₀ ⟨0, hp⟩).1, rfl⟩, ?_⟩
        change splitCentralizerEmb δ h₀ ∈ ConjAct.toConjAct x • ZK; rw [split_mem_conj_iff, hZK_eq]; intro i _
        have hi := (Subgroup.mem_iInf.mp hh₀ i).2
        change h₀ ∈ ConjAct.toConjAct (splitPrefix δ i.1 * x i) • (locCenter u ⊔ K) at hi
        rw [split_mem_conj_iff] at hi; simpa [splitCentralizerEmb_apply, mul_assoc] using hi
    rw [splitTwistedCompactModCenter_eq_map hp δ, hS_x_eq, Subgroup.relIndex_map_map_of_injective _ _ (splitCentralizerEmb_injective hp δ),
      Subgroup.relIndex_map_map_of_injective _ _ (splitCentralizerEmb_injective hp δ)]
    have hcomm : ∀ i : Fin p, 0 < T₀.relIndex (S_i i) ∧ 0 < (S_i i).relIndex T₀ := fun i ↦
      localSupportAux_commensurable (splitNorm δ) hreg K hK_open hK_comp (splitPrefix δ i.1 * x i)
    refine ⟨?_, ?_⟩
    · have hle : S' ≤ S_i ⟨0, hp⟩ := iInf_le S_i ⟨0, hp⟩
      have : Finite (S_i ⟨0, hp⟩ ⧸ T₀.subgroupOf (S_i ⟨0, hp⟩)) := (Nat.card_pos_iff.mp (hcomm ⟨0, hp⟩).1).2
      have hinj : Function.Injective (fun a : S' ⧸ T₀.subgroupOf S' ↦
          QuotientGroup.mk (s := T₀.subgroupOf (S_i ⟨0, hp⟩)) ⟨a.out.1, hle a.out.2⟩) := fun a b hab ↦ by
        rw [QuotientGroup.eq] at hab; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]; exact hab
      exact Nat.card_pos_iff.mpr ⟨⟨QuotientGroup.mk 1⟩, Finite.of_injective _ hinj⟩
    · have : ∀ i : Fin p, Finite (T₀ ⧸ (S_i i).subgroupOf T₀) := fun i ↦ (Nat.card_pos_iff.mp (hcomm i).2).2
      have hinj : Function.Injective (fun (a : T₀ ⧸ S'.subgroupOf T₀) (i : Fin p) ↦
          QuotientGroup.mk (s := (S_i i).subgroupOf T₀) a.out) := fun a b hab ↦ by
        rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
        refine Subgroup.mem_iInf.mpr fun i ↦ ?_
        have hi : QuotientGroup.mk (s := (S_i i).subgroupOf T₀) a.out = QuotientGroup.mk (s := (S_i i).subgroupOf T₀) b.out := congrFun hab i
        rwa [QuotientGroup.eq] at hi
      exact Nat.card_pos_iff.mpr ⟨⟨QuotientGroup.mk 1⟩, Finite.of_injective _ hinj⟩

end LocalSupportSplit
end Lib.HilbertGalois.BaseChange
