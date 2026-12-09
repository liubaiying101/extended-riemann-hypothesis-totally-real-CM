module

public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
public import Lib.HilbertGalois.Rational.GlueHelpers

/-!
# Local level, norm, and test-function definitions

Shared local algebraic vocabulary for `IwahoriSphericalLift`, `LocalWildMatching`,
`LocalTameAndUnramMatching`, and `QuatTwistedTrace`:
* `locMaxCompact`, `replaceLocalLevel`, `locUnitCong`, `locWildLevel`;
* `locTwistedNorm`, `IsLocalNormAt`, `localDoubleCosetTestFn`;
* `locCompactModCenter`, `locTwistedCompactModCenter`;
* `splitShift`, `splitNorm`, `splitTwistedCentralizer`, `splitTwistedCompactModCenter`,
  `splitTwistedOrbitalSum`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section LocalLevelsAndTests

variable {F L : Type} [Field F] [NumberField F]

/-- Local maximal compact subgroup `GL₂(𝓞_v) ≤ GL₂(F_v)`. -/
def locMaxCompact (v : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v)) :=
  (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))).range

/-- Enlarge a level subgroup `K ≤ Dˣ(𝔸_F^f)` at a single split place `v` by adjoining `φ_v⁻¹(L_v)`. -/
def replaceLocalLevel (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (L_v : Subgroup (GL (Fin 2) (New.LocField v))) : Subgroup D.QuatAdelic :=
  K ⊔ L_v.map ((D.singleQuatUnit v).comp (Units.map φ_v.symm.toMonoidHom))

/-- Local `ω_v⁻¹`-equivariant double-coset test function supported on `Z_v · K_v g₀ K_v`. -/
def localDoubleCosetTestFn {v : New.FinPlace F} (ω_v : (New.LocField v)ˣ →* ℂˣ)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (g₀ : GL (Fin 2) (New.LocField v)) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  open scoped Classical in
  if h : ∃ z : (New.LocField v)ˣ,
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
        (K_v : Set (GL (Fin 2) (New.LocField v))) * {g₀} *
          (K_v : Set (GL (Fin 2) (New.LocField v)))
  then (ω_v h.choose : ℂ)⁻¹
  else 0

/-- Principal unit congruence subgroup `1 + v^r 𝓞_v ≤ F_vˣ` (`r > 0`). -/
def locUnitCong (v : New.FinPlace F) (r : ℕ) (hr : 0 < r) : Subgroup (New.LocField v)ˣ where
  carrier := {u | Valued.v (u.val - 1) ≤ WithZero.exp (-(r : ℤ))}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have hlt : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ha1 : Valued.v a.val ≤ 1 := by
      have h : a.val = (a.val - 1) + 1 := by ring
      rw [h]; exact (Valuation.map_add _ _ _).trans (max_le (ha.trans hlt.le) (by simp))
    have hsplit : (a * b).val - 1 = a.val * (b.val - 1) + (a.val - 1) := by
      rw [Units.val_mul]; ring
    change Valued.v ((a * b).val - 1) ≤ _
    rw [hsplit]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' ha1).trans hb) ha)
  inv_mem' {a} ha := by
    have hlt : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ha_eq : Valued.v a.val = 1 := by
      have h : a.val = 1 + (a.val - 1) := by ring
      rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using ha.trans_lt hlt), map_one]
    have hsplit : a⁻¹.val - 1 = -(a⁻¹.val * (a.val - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
    change Valued.v (a⁻¹.val - 1) ≤ _
    rw [hsplit, Valuation.map_neg, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀,
      ha_eq, inv_one, one_mul]
    exact ha

/-- Canonical conjugation-invariant maximal compact-mod-center subgroup of `locCentralizer γ`. -/
def locCompactModCenter {v : New.FinPlace F} (γ : GL (Fin 2) (New.LocField v)) :
    Subgroup (GL (Fin 2) (New.LocField v)) :=
  (locCenter v ⊓ locCentralizer γ) ⊔
    Subgroup.closure {t ∈ locCentralizer γ | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}

/-- Local subgroup `K'_v = {g ∈ Γ₀(v^{r'}) | det g ∈ H ∧ g 1 1 ∈ U₂}` for
`1 + v^{r'} 𝓞_v ⊆ U₂ ≤ 𝓞_vˣ`. -/
def locWildLevel (v : New.FinPlace F) (r' : ℕ)
    (H U₂ : Subgroup (New.LocField v)ˣ)
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z) :
    Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {g | g ∈ locGamma0 v r' ∧ Matrix.GeneralLinearGroup.det g ∈ H ∧
    ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = g.val 1 1}
  one_mem' := ⟨one_mem _, by simp, 1, one_mem _, rfl⟩
  mul_mem' {a b} := by
    rintro ⟨ha0, hadet, ua, hua, hua_eq⟩ ⟨hb0, hbdet, ub, hub, hub_eq⟩
    refine ⟨mul_mem ha0 hb0, by rw [map_mul]; exact mul_mem hadet hbdet, ?_⟩
    rcases ha0 with ⟨Ma, rfl, ha10⟩
    rcases hb0 with ⟨Mb, rfl, hb10⟩
    have hb01 : Valued.v ((Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt v) (New.LocField v)) Mb).val 0 1) ≤ 1 :=
      New.mem_LocInt.mp (Mb.val 0 1).prop
    have huv_val : Valued.v ((ua * ub : (New.LocField v)ˣ) : New.LocField v) = 1 :=
      hU₂_unit (ua * ub) (mul_mem hua hub)
    set z : New.LocField v := ((ua * ub)⁻¹ : (New.LocField v)ˣ).val *
      ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma *
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb).val 1 1)
    have hz_sub : z - 1 = ((ua * ub)⁻¹ : (New.LocField v)ˣ).val *
        ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma).val 1 0 *
         (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb).val 0 1) := by
      dsimp only [z]
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ← hua_eq, ← hub_eq, ← Units.val_mul,
        mul_add, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_sub_cancel_right]
    have hz_val : Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) := by
      rw [hz_sub, Valuation.map_mul, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀,
        huv_val, inv_one, one_mul]
      exact (mul_le_of_le_one_right' hb01).trans ha10
    obtain ⟨w, hw, hw_eq⟩ := hU₂_cong z hz_val
    refine ⟨ua * ub * w, mul_mem (mul_mem hua hub) hw, ?_⟩
    rw [Units.val_mul, hw_eq]; dsimp only [z]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  inv_mem' {a} := by
    rintro ⟨ha0, hadet, ua, hua, hua_eq⟩
    have hinv0 : a⁻¹ ∈ locGamma0 v r' := inv_mem ha0
    refine ⟨hinv0, by rw [map_inv]; exact inv_mem hadet, ?_⟩
    rcases ha0 with ⟨Ma, rfl, ha10⟩
    rcases hinv0 with ⟨Mi, hMi, hi10⟩
    set g := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma
    have hg01 : Valued.v (g.val 0 1) ≤ 1 := New.mem_LocInt.mp (Ma.val 0 1).prop
    have hprod : (g⁻¹).val 1 0 * g.val 0 1 + (g⁻¹).val 1 1 * g.val 1 1 = 1 := by
      have h1 := congrFun (congrFun (show (g⁻¹).val * g.val = 1 by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
    set z : New.LocField v := (ua : New.LocField v) * (g⁻¹).val 1 1
    have hz_sub : z - 1 = -((g⁻¹).val 1 0 * g.val 0 1) := by
      dsimp only [z]; rw [hua_eq]; linear_combination hprod
    have hz_val : Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) := by
      rw [hz_sub, Valuation.map_neg, Valuation.map_mul]
      exact (mul_le_of_le_one_right' hg01).trans hi10
    obtain ⟨w, hw, hw_eq⟩ := hU₂_cong z hz_val
    refine ⟨ua⁻¹ * w, mul_mem (inv_mem hua) hw, ?_⟩
    rw [Units.val_mul, hw_eq]; dsimp only [z]
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Cyclic coordinate shift `i ↦ i + 1 (mod p)` on `Fin p → G` (split place Galois action). -/
def splitShift {p : ℕ} (hp : 0 < p) {G : Type*} (g : Fin p → G) : Fin p → G :=
  fun i ↦ g ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩

/-- Ordered product `g 0 * g 1 * ⋯ * g (p - 1)` in `G` (split place norm). -/
def splitNorm {p : ℕ} {G : Type*} [Monoid G] (g : Fin p → G) : G :=
  (List.ofFn g).prod

/-- Twisted centralizer `{h : Fin p → G | h⁻¹ * δ * splitShift hp h = δ}` at a split place. -/
def splitTwistedCentralizer {p : ℕ} (hp : 0 < p) {G : Type*} [Group G] (δ : Fin p → G) :
    Subgroup (Fin p → G) where
  carrier := {h | h⁻¹ * δ * splitShift hp h = δ}
  one_mem' := by ext i; simp [splitShift]
  mul_mem' {a b} ha hb := by
    ext i
    have hai := congrFun ha i
    have hbi := congrFun hb i
    simp only [Pi.mul_apply, Pi.inv_apply, splitShift] at hai hbi ⊢
    calc (a i * b i)⁻¹ * δ i * (a ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ *
            b ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩)
        = (b i)⁻¹ * ((a i)⁻¹ * δ i * a ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) *
            b ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by group
      _ = (b i)⁻¹ * δ i * b ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by rw [hai]
      _ = δ i := hbi
  inv_mem' {a} ha := by
    ext i
    have hai := congrFun ha i
    simp only [Pi.mul_apply, Pi.inv_apply, splitShift, inv_inv] at hai ⊢
    calc a i * δ i * (a ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩)⁻¹
        = a i * ((a i)⁻¹ * δ i * a ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) *
            (a ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩)⁻¹ := by rw [hai]
      _ = δ i := by group

/-- Canonical compact-mod-center subgroup of `splitTwistedCentralizer` at a split place. -/
def splitTwistedCompactModCenter {u : New.FinPlace F} {p : ℕ} (hp : 0 < p)
    (δ : Fin p → GL (Fin 2) (New.LocField u)) :
    Subgroup (Fin p → GL (Fin 2) (New.LocField u)) :=
  (Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊓ splitTwistedCentralizer hp δ) ⊔
    Subgroup.closure {t ∈ splitTwistedCentralizer hp δ |
      ∀ i : Fin p, Valued.v (t i).val.trace ≤ 1 ∧ Valued.v (t i).val.det = 1}

/-- Purely algebraic discrete twisted orbital sum at a split place `u`. -/
def splitTwistedOrbitalSum {u : New.FinPlace F} {p : ℕ} (hp : 0 < p)
    (H T₀ K : Subgroup (Fin p → GL (Fin 2) (New.LocField u)))
    (Φ : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ)
    (δ : Fin p → GL (Fin 2) (New.LocField u)) : ℂ :=
  let ZK := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ K
  ∑ᶠ x : DoubleCoset.Quotient H ZK,
    let S_x := H ⊓ (ConjAct.toConjAct x.out • ZK)
    ((T₀.relIndex S_x : ℂ)⁻¹ * (S_x.relIndex T₀ : ℂ)) *
      Φ (x.out⁻¹ * δ * splitShift hp x.out)

variable [Field L] [NumberField L] [Algebra F L]

/-- Local norm map `(New.LocField w)ˣ →* (New.LocField u)ˣ` transported along `hw : w.below F = u`. -/
def localNormAt {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) :
    (New.LocField w)ˣ →* (New.LocField u)ˣ :=
  hw ▸ New.localNorm F w

/-- `p`-fold twisted norm `δ · σ(δ) · ⋯ · σ^{p-1}(δ)` in `GL₂(L_w)`. -/
def locTwistedNorm {w : New.FinPlace L} (σ_loc : New.LocField w →+* New.LocField w) :
    ℕ → GL (Fin 2) (New.LocField w) → GL (Fin 2) (New.LocField w)
  | 0, _ => 1
  | n + 1, δ =>
      δ * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc n δ)

/-- Local norm correspondence `N(δ) ∼ γ` at a place `w` over `u` fixed by `σ_loc`. -/
def IsLocalNormAt {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (σ_loc : New.LocField w →+* New.LocField w) (p : ℕ)
    (δ : GL (Fin 2) (New.LocField w)) (γ : GL (Fin 2) (New.LocField u)) : Prop :=
  ∃ h : GL (Fin 2) (New.LocField w),
    h⁻¹ * locTwistedNorm σ_loc p δ * h =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) γ

/-- Canonical `σ`-conjugation-invariant maximal compact-mod-center subgroup of
`locTwistedCentralizer σ_loc δ`. -/
def locTwistedCompactModCenter {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (δ : GL (Fin 2) (New.LocField w)) :
    Subgroup (GL (Fin 2) (New.LocField w)) :=
  (locCenter w ⊓ locTwistedCentralizer σ_loc δ) ⊔
    Subgroup.closure {t ∈ locTwistedCentralizer σ_loc δ |
      Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1}

/-- Galois automorphism action on `(baseChangeQuat D L).Carrierˣ` induced by `σ ∈ Gal(L/F)`. -/
def galoisCarrier (D : QuatAlg F) (σ : L ≃ₐ[F] L) :
    (baseChangeQuat D L).Carrierˣ →* (baseChangeQuat D L).Carrierˣ :=
  let φ : (baseChangeQuat D L).Carrier →+* (baseChangeQuat D L).Carrier :=
    { toFun := fun x ↦ ⟨σ x.re, σ x.imI, σ x.imJ, σ x.imK⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by
        have ha : σ (baseChangeQuat D L).a = (baseChangeQuat D L).a := σ.commutes D.a
        have hb : σ (baseChangeQuat D L).b = (baseChangeQuat D L).b := σ.commutes D.b
        ext <;> simp [ha, hb]
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp }
  Units.map φ.toMonoidHom

/-- Global `p`-fold twisted norm `δ · σ(δ) · ⋯ · σ^{p-1}(δ)` in `(baseChangeQuat D L).Carrierˣ`. -/
def globalTwistedNorm (D : QuatAlg F) (σ : L ≃ₐ[F] L) :
    ℕ → (baseChangeQuat D L).Carrierˣ → (baseChangeQuat D L).Carrierˣ
  | 0, _ => 1
  | n + 1, δ =>
      δ * galoisCarrier D σ (globalTwistedNorm D σ n δ)

/-- Galois intertwining operator `I_σ` on `DefiniteQuatFn (baseChangeQuat D L) (parallel k)`:
`(I_σ f)(g) = galoisWeightMap σ k (f (galoisAdelic D σ.symm g))` (the `σ.symm` on the adelic
argument makes `I_σ` preserve left `D_Lˣ`-equivariance for every prime degree `p`). -/
def galoisIntertwiner [NumberField.IsTotallyReal L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ) :
    DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k) →ₗ[ℂ]
      DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k) where
  toFun f g := galoisWeightMap σ k (f (galoisAdelic D σ.symm g))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := funext fun g ↦ map_smul (galoisWeightMap σ k) c (f (galoisAdelic D σ.symm g))

/-- Dualized local `K'`-representation `r : decompGroup Gal(New.Ω/F) A →* GL₂(FractionRing O')`
attached to an arithmetic-Frobenius representation `ρ : Gal(New.Ω/F) →* GL₂(O')`. -/
def dualDecompRepK [Algebra F New.Ω] {O' : Type} [CommRing O'] [IsDomain O']
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (A : New.ClosurePlace) :
    New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) (FractionRing O') :=
  (Lib.HilbertGalois.Rational.dualGL2.comp
    ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ)).comp
    (New.decompGroup Gal(New.Ω/F) A).subtype

end LocalLevelsAndTests

end Lib.HilbertGalois.BaseChange
