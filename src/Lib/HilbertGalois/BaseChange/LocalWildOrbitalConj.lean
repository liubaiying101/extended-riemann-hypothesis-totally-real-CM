module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs

/-!
# Conjugation invariance of the discrete (twisted) orbital sums

For an arbitrary ring endomorphism `τ` of `L_w`, level `K` and test function `Φ` with
`Φ (k⁻¹ g τ(k)) = Φ g` on `Z_w ⊔ K`:
* `mem_locTwistedCentralizer_twisted_conj_iff`, `mem_locTwistedCompactModCenter_twisted_conj_iff`:
  transport of the twisted centralizer and its canonical compact-mod-center subgroup;
* `localTwistedOrbitalSum_twisted_conj`: `TO_{y⁻¹ δ τ(y)}(Φ) = TO_δ(Φ)`;
* `localOrbitalSum_conj`: `O_{y⁻¹ γ y}(φ) = O_γ(φ)` (the case `τ = id`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildOrbitalConj

variable {L : Type} [Field L] [NumberField L]

private lemma scalar_mul_comm {K : Type*} [Field K] (z : Kˣ) (g : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
  ext i j
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

private lemma conjAct_locCenter {v : New.FinPlace L}
    (y : GL (Fin 2) (New.LocField v)) :
    ConjAct.toConjAct y • locCenter v = locCenter v := by
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  simp only [locCenter, MonoidHom.mem_range]
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩
  · calc Matrix.GeneralLinearGroup.scalar (Fin 2) z
        = y * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * y⁻¹) := by
          rw [← mul_assoc, ← scalar_mul_comm, mul_assoc, mul_inv_cancel, mul_one]
      _ = y * (y⁻¹ * g * y) * y⁻¹ := by rw [hz]; group
      _ = g := by group
  · calc Matrix.GeneralLinearGroup.scalar (Fin 2) z
        = y⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * y) := by
          rw [← mul_assoc, ← scalar_mul_comm, mul_assoc, inv_mul_cancel, mul_one]
      _ = y⁻¹ * (g * y) := by rw [hz]
      _ = y⁻¹ * g * y := by rw [← mul_assoc]

private lemma relIndex_pointwise_smul {G α : Type*} [Group G] [Group α]
    [MulDistribMulAction α G] (a : α) (T₀ S : Subgroup G) :
    (a • T₀).relIndex (a • S) = T₀.relIndex S := by
  simp only [Subgroup.pointwise_smul_def]
  exact Subgroup.relIndex_map_map_of_injective T₀ S (MulAction.injective a)

private lemma conjAct_compactModCenter_eq {v : New.FinPlace L}
    (H' H : Subgroup (GL (Fin 2) (New.LocField v)))
    (y : GL (Fin 2) (New.LocField v)) (hH : ConjAct.toConjAct y • H' = H) :
    ConjAct.toConjAct y •
        ((locCenter v ⊓ H') ⊔
          Subgroup.closure {t ∈ H' | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}) =
      (locCenter v ⊓ H) ⊔
        Subgroup.closure {t ∈ H | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1} := by
  rw [Subgroup.smul_sup, Subgroup.smul_inf, conjAct_locCenter, hH, Subgroup.smul_closure]
  congr 2
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
    inv_inv]
  simp only [Set.mem_ofPred_eq]
  have ht_mem : y⁻¹ * t * y ∈ H' ↔ t ∈ H := by
    rw [← hH, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]
  have htr : (y⁻¹ * t * y : GL (Fin 2) (New.LocField v)).val.trace = t.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hdet : (y⁻¹ * t * y : GL (Fin 2) (New.LocField v)).val.det = t.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm t.val.det,
      ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.det_one, one_mul]
  rw [ht_mem, htr, hdet]

private lemma finsum_doubleCoset_conj_eq {G : Type*} [Group G]
    (H' T₀' H T₀ ZK : Subgroup G) (ZK_set : Set G) (y : G)
    (h1 : (1 : G) ∈ ZK_set) (hsub : ∀ k ∈ ZK_set, k ∈ ZK)
    (hH : ConjAct.toConjAct y • H' = H)
    (hT₀ : ConjAct.toConjAct y • T₀' = T₀)
    (hT₀_norm : ∀ h ∈ H, ConjAct.toConjAct h • T₀ = T₀)
    (f' f : G → ℂ)
    (hf : ∀ (g : G), ∀ h ∈ H, ∀ k ∈ ZK, f (h * (y * g) * k) = f' g) :
    (∑ᶠ x : DoubleCoset.Quotient (H' : Set G) ZK_set,
      ((T₀'.relIndex (H' ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
        ((H' ⊓ (ConjAct.toConjAct x.out • ZK)).relIndex T₀' : ℂ)) * f' x.out) =
    (∑ᶠ x : DoubleCoset.Quotient (H : Set G) ZK_set,
      ((T₀.relIndex (H ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
        ((H ⊓ (ConjAct.toConjAct x.out • ZK)).relIndex T₀ : ℂ)) * f x.out) := by
  have hdc : ∀ (u : G) (A B : Subgroup G), ConjAct.toConjAct u • A = B → ∀ a : G,
      DoubleCoset.doubleCoset (u * a) (B : Set G) ZK_set =
        (fun g ↦ u * g) '' DoubleCoset.doubleCoset a (A : Set G) ZK_set := by
    intro u A B hu a
    have hmem : ∀ {x : G}, x ∈ A → u * x * u⁻¹ ∈ B := fun hx ↦
      hu ▸ Subgroup.smul_mem_pointwise_smul _ _ _ hx
    have hmem' : ∀ {x : G}, x ∈ B → u⁻¹ * x * u ∈ A := fun hx ↦ by
      rwa [← hu, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv] at hx
    ext z
    simp only [DoubleCoset.mem_doubleCoset, Set.mem_image]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨(u⁻¹ * h * u) * a * k, ⟨u⁻¹ * h * u, hmem' hh, k, hk, rfl⟩, by group⟩
    · rintro ⟨x, ⟨h', hh', k, hk, rfl⟩, rfl⟩
      exact ⟨u * h' * u⁻¹, hmem hh', k, hk, by group⟩
  have hH' : ConjAct.toConjAct y⁻¹ • H = H' := by
    rw [← hH, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  let toF : DoubleCoset.Quotient (H' : Set G) ZK_set →
      DoubleCoset.Quotient (H : Set G) ZK_set :=
    Quotient.lift (fun g ↦ Quotient.mk'' (y * g)) fun a b hab ↦
      Quotient.eq.mpr (by
        have hab' : DoubleCoset.doubleCoset a (H' : Set G) ZK_set =
            DoubleCoset.doubleCoset b (H' : Set G) ZK_set := hab
        show DoubleCoset.doubleCoset (y * a) (H : Set G) ZK_set =
            DoubleCoset.doubleCoset (y * b) (H : Set G) ZK_set
        rw [hdc y H' H hH, hdc y H' H hH, hab'])
  let invF : DoubleCoset.Quotient (H : Set G) ZK_set →
      DoubleCoset.Quotient (H' : Set G) ZK_set :=
    Quotient.lift (fun g ↦ Quotient.mk'' (y⁻¹ * g)) fun a b hab ↦
      Quotient.eq.mpr (by
        have hab' : DoubleCoset.doubleCoset a (H : Set G) ZK_set =
            DoubleCoset.doubleCoset b (H : Set G) ZK_set := hab
        show DoubleCoset.doubleCoset (y⁻¹ * a) (H' : Set G) ZK_set =
            DoubleCoset.doubleCoset (y⁻¹ * b) (H' : Set G) ZK_set
        rw [hdc y⁻¹ H H' hH', hdc y⁻¹ H H' hH', hab'])
  let e : DoubleCoset.Quotient (H' : Set G) ZK_set ≃
      DoubleCoset.Quotient (H : Set G) ZK_set :=
    { toFun := toF
      invFun := invF
      left_inv := Quotient.ind fun g ↦ by
        change Quotient.mk'' (y⁻¹ * (y * g)) = Quotient.mk'' g
        rw [inv_mul_cancel_left]
      right_inv := Quotient.ind fun g ↦ by
        change Quotient.mk'' (y * (y⁻¹ * g)) = Quotient.mk'' g
        rw [mul_inv_cancel_left] }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun x ↦ ?_
  have hex : e x = Quotient.mk (DoubleCoset.setoid (H : Set G) ZK_set) (y * x.out) := by
    conv_lhs => rw [← @Quotient.out_eq' _ (DoubleCoset.setoid (H' : Set G) ZK_set) x]
    rfl
  have hquot : Quotient.mk (DoubleCoset.setoid (H : Set G) ZK_set) (y * x.out) =
      Quotient.mk (DoubleCoset.setoid (H : Set G) ZK_set) (e x).out := by
    rw [← hex]
    exact (@Quotient.out_eq' _ (DoubleCoset.setoid (H : Set G) ZK_set) (e x)).symm
  have hout : DoubleCoset.doubleCoset (y * x.out) (H : Set G) ZK_set =
      DoubleCoset.doubleCoset (e x).out (H : Set G) ZK_set :=
    Quotient.exact hquot
  have hout_mem : (e x).out ∈ DoubleCoset.doubleCoset (y * x.out) (H : Set G) ZK_set := by
    rw [hout]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, H.one_mem, 1, h1, by simp⟩
  obtain ⟨h, hh, k, hk_set, h_eq⟩ := DoubleCoset.mem_doubleCoset.mp hout_mem
  have hk : k ∈ ZK := hsub k hk_set
  have hS : H ⊓ (ConjAct.toConjAct (e x).out • ZK) =
      ConjAct.toConjAct h • (ConjAct.toConjAct y • (H' ⊓ (ConjAct.toConjAct x.out • ZK))) := by
    rw [h_eq]
    simp only [map_mul, mul_smul,
      Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hk),
      Subgroup.smul_inf, hH,
      Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh)]
  have hT : ConjAct.toConjAct h • (ConjAct.toConjAct y • T₀') = T₀ := by
    rw [hT₀, hT₀_norm h hh]
  rw [show T₀.relIndex (H ⊓ (ConjAct.toConjAct (e x).out • ZK)) =
      T₀'.relIndex (H' ⊓ (ConjAct.toConjAct x.out • ZK)) from by
    rw [hS, ← hT, relIndex_pointwise_smul, relIndex_pointwise_smul],
    show (H ⊓ (ConjAct.toConjAct (e x).out • ZK)).relIndex T₀ =
      (H' ⊓ (ConjAct.toConjAct x.out • ZK)).relIndex T₀' from by
    rw [hS, ← hT, relIndex_pointwise_smul, relIndex_pointwise_smul],
    h_eq, hf x.out h hh k hk]

private lemma conjAct_locCentralizer {v : New.FinPlace L} (γ y : GL (Fin 2) (New.LocField v)) :
    ConjAct.toConjAct y • locCentralizer (y⁻¹ * γ * y) = locCentralizer γ := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  change (y⁻¹ * h * y)⁻¹ * (y⁻¹ * γ * y) * (y⁻¹ * h * y) = y⁻¹ * γ * y ↔ h⁻¹ * γ * h = γ
  constructor <;> intro hh
  · calc h⁻¹ * γ * h = y * ((y⁻¹ * h * y)⁻¹ * (y⁻¹ * γ * y) * (y⁻¹ * h * y)) * y⁻¹ := by group
      _ = y * (y⁻¹ * γ * y) * y⁻¹ := by rw [hh]
      _ = γ := by group
  · calc (y⁻¹ * h * y)⁻¹ * (y⁻¹ * γ * y) * (y⁻¹ * h * y)
        = y⁻¹ * (h⁻¹ * γ * h) * y := by group
      _ = y⁻¹ * γ * y := by rw [hh]

/-- `h` lies in the twisted centralizer of `y⁻¹ δ τ(y)` iff `y h y⁻¹` lies in that of `δ`. -/
theorem mem_locTwistedCentralizer_twisted_conj_iff {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (δ y h : GL (Fin 2) (New.LocField w)) :
    h ∈ locTwistedCentralizer τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) ↔
      y * h * y⁻¹ ∈ locTwistedCentralizer τ δ := by
  change h⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
      Matrix.GeneralLinearGroup.map τ h = y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y ↔
    (y * h * y⁻¹)⁻¹ * δ * Matrix.GeneralLinearGroup.map τ (y * h * y⁻¹) = δ
  rw [map_mul, map_mul, map_inv]
  constructor <;> intro hh
  · calc (y * h * y⁻¹)⁻¹ * δ * (Matrix.GeneralLinearGroup.map τ y *
          Matrix.GeneralLinearGroup.map τ h * (Matrix.GeneralLinearGroup.map τ y)⁻¹)
        = y * (h⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
            Matrix.GeneralLinearGroup.map τ h) * (Matrix.GeneralLinearGroup.map τ y)⁻¹ := by
          group
      _ = y * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
            (Matrix.GeneralLinearGroup.map τ y)⁻¹ := by rw [hh]
      _ = δ := by group
  · calc h⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) * Matrix.GeneralLinearGroup.map τ h
        = y⁻¹ * ((y * h * y⁻¹)⁻¹ * δ * (Matrix.GeneralLinearGroup.map τ y *
            Matrix.GeneralLinearGroup.map τ h * (Matrix.GeneralLinearGroup.map τ y)⁻¹)) *
            Matrix.GeneralLinearGroup.map τ y := by group
      _ = y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y := by rw [hh]

private lemma conjAct_locTwistedCentralizer {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (δ y : GL (Fin 2) (New.LocField w)) :
    ConjAct.toConjAct y • locTwistedCentralizer τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) =
      locTwistedCentralizer τ δ := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv, mem_locTwistedCentralizer_twisted_conj_iff,
    show y * (y⁻¹ * h * y) * y⁻¹ = h by group]

/-- `h` lies in `locTwistedCompactModCenter τ (y⁻¹ δ τ(y))` iff `y h y⁻¹` lies in
`locTwistedCompactModCenter τ δ` (trace, determinant and the centre are conjugation invariant). -/
theorem mem_locTwistedCompactModCenter_twisted_conj_iff {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (δ y h : GL (Fin 2) (New.LocField w)) :
    h ∈ locTwistedCompactModCenter τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) ↔
      y * h * y⁻¹ ∈ locTwistedCompactModCenter τ δ := by
  have hconj := conjAct_compactModCenter_eq
    (locTwistedCentralizer τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y))
    (locTwistedCentralizer τ δ) y (conjAct_locTwistedCentralizer τ δ y)
  change ConjAct.toConjAct y • locTwistedCompactModCenter τ
      (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) =
    locTwistedCompactModCenter τ δ at hconj
  rw [← hconj, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv, show y⁻¹ * (y * h * y⁻¹) * y = h by group]

/-- **`τ`-conjugation invariance of the discrete twisted orbital sum** (no hypothesis on `δ`, `τ`;
junk values of `finsum` and `relIndex` match on both sides). -/
theorem localTwistedOrbitalSum_twisted_conj {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (K : Subgroup (GL (Fin 2) (New.LocField w)))
    (Φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hΦ : ∀ g k : GL (Fin 2) (New.LocField w), k ∈ locCenter w ⊔ K →
      Φ (k⁻¹ * g * Matrix.GeneralLinearGroup.map τ k) = Φ g)
    (δ y : GL (Fin 2) (New.LocField w)) :
    localTwistedOrbitalSum τ
        (locTwistedCentralizer τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y))
        (locTwistedCompactModCenter τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y)) K Φ
        (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) =
      localTwistedOrbitalSum τ (locTwistedCentralizer τ δ) (locTwistedCompactModCenter τ δ)
        K Φ δ := by
  dsimp only [localTwistedOrbitalSum]
  refine finsum_doubleCoset_conj_eq
    (locTwistedCentralizer τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y))
    (locTwistedCompactModCenter τ (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y))
    (locTwistedCentralizer τ δ) (locTwistedCompactModCenter τ δ)
    (locCenter w ⊔ K) ((locCenter w ⊔ K : Subgroup _) : Set _) y
    (locCenter w ⊔ K).one_mem (fun _ hk ↦ hk)
    (conjAct_locTwistedCentralizer τ δ y)
    (conjAct_compactModCenter_eq _ _ y (conjAct_locTwistedCentralizer τ δ y))
    (fun h hh ↦ conjAct_compactModCenter_eq _ _ h
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh)))
    (fun g ↦ Φ (g⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
      Matrix.GeneralLinearGroup.map τ g))
    (fun g ↦ Φ (g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g))
    fun g h hh k hk ↦ ?_
  have hh' : h⁻¹ * δ * Matrix.GeneralLinearGroup.map τ h = δ := hh
  have heq : (h * (y * g) * k)⁻¹ * δ * Matrix.GeneralLinearGroup.map τ (h * (y * g) * k) =
      k⁻¹ * (g⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
        Matrix.GeneralLinearGroup.map τ g) * Matrix.GeneralLinearGroup.map τ k := by
    simp only [map_mul]
    calc (h * (y * g) * k)⁻¹ * δ *
          (Matrix.GeneralLinearGroup.map τ h *
            (Matrix.GeneralLinearGroup.map τ y * Matrix.GeneralLinearGroup.map τ g) *
            Matrix.GeneralLinearGroup.map τ k)
        = k⁻¹ * g⁻¹ * y⁻¹ * (h⁻¹ * δ * Matrix.GeneralLinearGroup.map τ h) *
            Matrix.GeneralLinearGroup.map τ y * Matrix.GeneralLinearGroup.map τ g *
            Matrix.GeneralLinearGroup.map τ k := by group
      _ = k⁻¹ * (g⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y) *
            Matrix.GeneralLinearGroup.map τ g) * Matrix.GeneralLinearGroup.map τ k := by
          rw [hh']; group
  rw [heq, hΦ _ k hk]

/-- **Conjugation invariance of the discrete orbital sum** (no hypothesis on `γ`). -/
theorem localOrbitalSum_conj {v : New.FinPlace L}
    (K : Subgroup (GL (Fin 2) (New.LocField v))) (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ : ∀ g k : GL (Fin 2) (New.LocField v), k ∈ locCenter v ⊔ K → φ (k⁻¹ * g * k) = φ g)
    (γ y : GL (Fin 2) (New.LocField v)) :
    localOrbitalSum (locCentralizer (y⁻¹ * γ * y)) (locCompactModCenter (y⁻¹ * γ * y)) K φ
        (y⁻¹ * γ * y) =
      localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) K φ γ := by
  dsimp only [localOrbitalSum]
  refine finsum_doubleCoset_conj_eq (locCentralizer (y⁻¹ * γ * y))
    (locCompactModCenter (y⁻¹ * γ * y)) (locCentralizer γ) (locCompactModCenter γ)
    (locCenter v ⊔ K) ((locCenter v ⊔ K : Subgroup _) : Set _) y
    (locCenter v ⊔ K).one_mem (fun _ hk ↦ hk)
    (conjAct_locCentralizer γ y)
    (conjAct_compactModCenter_eq _ _ y (conjAct_locCentralizer γ y))
    (fun h hh ↦ conjAct_compactModCenter_eq _ _ h
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh)))
    (fun g ↦ φ (g⁻¹ * (y⁻¹ * γ * y) * g)) (fun g ↦ φ (g⁻¹ * γ * g))
    fun g h hh k hk ↦ ?_
  have hh' : h⁻¹ * γ * h = γ := hh
  have heq : (h * (y * g) * k)⁻¹ * γ * (h * (y * g) * k) =
      k⁻¹ * (g⁻¹ * (y⁻¹ * γ * y) * g) * k := by
    calc (h * (y * g) * k)⁻¹ * γ * (h * (y * g) * k)
        = k⁻¹ * g⁻¹ * y⁻¹ * (h⁻¹ * γ * h) * y * g * k := by group
      _ = k⁻¹ * (g⁻¹ * (y⁻¹ * γ * y) * g) * k := by rw [hh']; group
  rw [heq, hφ _ k hk]

end WildOrbitalConj

end Lib.HilbertGalois.BaseChange
