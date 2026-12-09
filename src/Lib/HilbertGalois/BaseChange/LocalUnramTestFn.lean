module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Maximal compact membership and unit test-function properties

Characterizes `locMaxCompact`, `locCenter ⊔ locMaxCompact`, and evaluates
`localDoubleCosetTestFn ω (locMaxCompact v) 1` for unramified central characters `ω`:
* `locMaxCompact_mem_iff`, `locCenter_sup_maxCompact_mem_iff`,
  `unram_locMap_mem_center_sup_maxCompact_iff`;
* `unram_testFn_unit_eq`, `unram_testFn_unit_eq_zero`, `unram_testFn_unit_conj`,
  `unram_testFn_unit_twisted_conj`, `unram_testFn_unit_scalar_mul`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

private lemma scalar_inv_mul_val {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R)
    (i j : Fin 2) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g).val i j = z⁻¹.val * g.val i j := by
  rw [← map_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [Matrix.GeneralLinearGroup.scalar]

private lemma scalar_inv_mul_det {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g).val.det = (z⁻¹.val) ^ 2 * g.val.det := by
  rw [← map_inv, Units.val_mul, Matrix.det_mul, Matrix.det_fin_two]
  simp [Matrix.GeneralLinearGroup.scalar, sq]

private lemma map_scalar_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : Rˣ) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]

private lemma mem_doubleCoset_one_iff {G : Type*} [Group G] (K : Subgroup G) (x : G) :
    x ∈ (K : Set G) * {1} * (K : Set G) ↔ x ∈ K := by
  constructor
  · rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩; simpa using K.mul_mem ha hb
  · intro hx; exact ⟨x * 1, ⟨x, hx, 1, rfl, rfl⟩, 1, K.one_mem, by simp⟩

private lemma scalar_conj_eq {R : Type*} [CommRing R] (z c s : Rˣ) (g k₀ k₁ : GL (Fin 2) R) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀)⁻¹ * g *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) s * k₁)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * s) *
        (k₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) * k₁) := by
  have h1 : (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀)⁻¹ * g =
      k₀⁻¹ * g * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
    rw [mul_inv_rev, mul_assoc, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute c⁻¹ g,
      ← mul_assoc]
  have h2 : k₀⁻¹ * g * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) s * k₁) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * s) * (k₀⁻¹ * g * k₁) := by
    rw [← mul_assoc _ (Matrix.GeneralLinearGroup.scalar (Fin 2) s) k₁,
      mul_assoc (k₀⁻¹ * g), ← map_mul,
      ← Matrix.GeneralLinearGroup.scalar_commute (c⁻¹ * s) (k₀⁻¹ * g), mul_assoc]
  rw [h1, h2, ← map_inv, ← mul_assoc,
    Matrix.GeneralLinearGroup.scalar_commute z⁻¹ (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * s)),
    mul_assoc]
  congr 1
  rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹),
    ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹) k₀⁻¹ g,
    Matrix.GeneralLinearGroup.scalar_commute z⁻¹ k₀⁻¹, map_inv, mul_assoc]
  simp only [mul_assoc]

section UnramTestFn

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- An element of `GL₂(F_v)` lies in `locMaxCompact v = GL₂(𝓞_v)` iff all entries have valuation
`≤ 1` and its determinant has valuation `1`. -/
theorem locMaxCompact_mem_iff {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v)) :
    g ∈ locMaxCompact v ↔
      (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨fun i j ↦ New.mem_LocInt.mp (M.val i j).prop, ?_⟩
    have h1 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) M.val.det) ≤ 1 :=
      New.mem_LocInt.mp M.val.det.prop
    have h2 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det) ≤ 1 :=
      New.mem_LocInt.mp (M⁻¹).val.det.prop
    have hmul : algebraMap (New.LocInt v) (New.LocField v) M.val.det *
        algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, map_one]
    rw [show (Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt v) (New.LocField v)) M).val.det =
        algebraMap (New.LocInt v) (New.LocField v) M.val.det by simp [Matrix.det_fin_two]]
    refine le_antisymm h1 (le_of_not_gt fun hlt ↦ ?_)
    have : Valued.v (1 : New.LocField v) < 1 :=
      by rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2
    simp at this
  · rintro ⟨hent, hdet⟩
    have hdet_inv : (g.val.det)⁻¹ ∈ New.LocInt v :=
      New.mem_LocInt.mpr (by rw [map_inv₀, hdet, inv_one])
    have hinv_eq : (g⁻¹).val = (g.val.det)⁻¹ • g.val.adjugate := by
      have h1 : g.val * ((g.val.det)⁻¹ • g.val.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
          inv_mul_cancel₀ (fun h ↦ by simp [h] at hdet), one_smul]
      calc (g⁻¹).val = ((g⁻¹).val * g.val) * ((g.val.det)⁻¹ • g.val.adjugate) := by
            rw [Matrix.mul_assoc, h1, Matrix.mul_one]
        _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hinv_ent : ∀ i j, (g⁻¹).val i j ∈ New.LocInt v := fun i j ↦ by
      rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
      refine Subring.mul_mem _ hdet_inv ?_
      rw [Matrix.adjugate_fin_two]; fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, hent]
    refine ⟨⟨Matrix.of fun i j ↦ ⟨g.val i j, New.mem_LocInt.mpr (hent i j)⟩,
      Matrix.of fun i j ↦ ⟨(g⁻¹).val i j, hinv_ent i j⟩,
      funext fun i ↦ funext fun j ↦ Subtype.ext <| by
        have hij := congrFun (congrFun (show g.val * (g⁻¹).val = 1 by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i) j
        rw [Matrix.mul_apply, Fin.sum_univ_two] at hij
        fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij,
      funext fun i ↦ funext fun j ↦ Subtype.ext <| by
        have hij := congrFun (congrFun (show (g⁻¹).val * g.val = 1 by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j
        rw [Matrix.mul_apply, Fin.sum_univ_two] at hij
        fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij⟩,
      by ext i j; rfl⟩

omit [Algebra F L] in
private lemma locMaxCompact_map_of_v_eq {v : New.FinPlace F} {w : New.FinPlace L}
    (f : New.LocField v →+* New.LocField w) (hf : ∀ x, Valued.v (f x) = Valued.v x)
    {g : GL (Fin 2) (New.LocField v)} (hg : g ∈ locMaxCompact v) :
    Matrix.GeneralLinearGroup.map f g ∈ locMaxCompact w := by
  rw [locMaxCompact_mem_iff] at hg ⊢
  exact ⟨fun i j ↦ by
    rw [show (Matrix.GeneralLinearGroup.map f g).val i j = f (g.val i j) from rfl, hf]
    exact hg.1 i j, by
    rw [show (Matrix.GeneralLinearGroup.map f g).val.det = f g.val.det by
      simp [Matrix.det_fin_two], hf, hg.2]⟩

/-- An element of `GL₂(F_v)` lies in `locCenter v ⊔ locMaxCompact v` iff some scalar translate
lies in `locMaxCompact v`. -/
theorem locCenter_sup_maxCompact_mem_iff {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v)) :
    g ∈ locCenter v ⊔ locMaxCompact v ↔
      ∃ z : (New.LocField v)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ locMaxCompact v := by
  let P : Subgroup (GL (Fin 2) (New.LocField v)) :=
    { carrier := {x | ∃ z : (New.LocField v)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * x ∈ locMaxCompact v}
      one_mem' := ⟨1, by simp [one_mem]⟩
      mul_mem' := by
        rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
        refine ⟨za * zb, ?_⟩
        have hcomm := Matrix.GeneralLinearGroup.scalar_commute zb⁻¹
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) za)⁻¹ * a)
        rw [map_inv] at hcomm
        have heq : (Matrix.GeneralLinearGroup.scalar (Fin 2) (za * zb))⁻¹ * (a * b) =
            ((Matrix.GeneralLinearGroup.scalar (Fin 2) za)⁻¹ * a) *
              ((Matrix.GeneralLinearGroup.scalar (Fin 2) zb)⁻¹ * b) := by
          rw [map_mul, mul_inv_rev, mul_assoc ((Matrix.GeneralLinearGroup.scalar (Fin 2) zb)⁻¹),
            ← mul_assoc ((Matrix.GeneralLinearGroup.scalar (Fin 2) za)⁻¹) a b,
            ← mul_assoc ((Matrix.GeneralLinearGroup.scalar (Fin 2) zb)⁻¹) _ b, hcomm]
          simp only [mul_assoc]
        exact heq ▸ mul_mem ha hb
      inv_mem' := by
        rintro a ⟨z, ha⟩
        refine ⟨z⁻¹, ?_⟩
        rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹)⁻¹ * a⁻¹ =
            ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * a)⁻¹ by
          rw [map_inv, inv_inv, mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.scalar_commute z a⁻¹]]
        exact inv_mem ha }
  constructor
  · exact fun hg ↦ (sup_le (fun _ ⟨z, hz⟩ ↦ ⟨z, by simp [← hz, one_mem]⟩)
      (fun _ hg' ↦ ⟨1, by simpa using hg'⟩) : locCenter v ⊔ locMaxCompact v ≤ P) hg
  · rintro ⟨z, hz⟩
    rw [← mul_inv_cancel_left (Matrix.GeneralLinearGroup.scalar (Fin 2) z) g]
    exact mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hz)

/-- At an inert unramified place (`e = 1`), `map ι g ∈ Z_w ⊔ K_w` iff `g ∈ Z_u ⊔ K_u`. -/
theorem unram_locMap_mem_center_sup_maxCompact_iff {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (g : GL (Fin 2) (New.LocField u)) :
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g ∈
        locCenter w ⊔ locMaxCompact w ↔
      g ∈ locCenter u ⊔ locMaxCompact u := by
  have hv_incl : ∀ x : New.LocField u,
      Valued.v (New.locMap (algebraMap F L) hw x) = Valued.v x :=
    unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  constructor
  · intro hg
    obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp hg
    rw [locMaxCompact_mem_iff] at hz
    have hz0 : Valued.v z.val ≠ 0 := by simp
    let z₀ : (New.LocField u)ˣ := (New.uniformizer u) ^ (-WithZero.log (Valued.v z.val))
    have hz₀_val : Valued.v z₀.val = Valued.v z.val := by
      change Valued.v (((New.uniformizer u) ^ (-WithZero.log (Valued.v z.val))).val) = Valued.v z.val
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
      simp [WithZero.exp_log hz0]
    rw [locCenter_sup_maxCompact_mem_iff]
    refine ⟨z₀, (locMaxCompact_mem_iff _).mpr ⟨fun i j ↦ ?_, ?_⟩⟩
    · have h1 := hz.1 i j
      rw [scalar_inv_mul_val, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, ← hz₀_val,
        show ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g).val i j) =
          New.locMap (algebraMap F L) hw (g.val i j) from rfl, hv_incl] at h1
      simpa [scalar_inv_mul_val] using h1
    · have h2 := hz.2
      rw [scalar_inv_mul_det, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val,
        map_inv₀, ← hz₀_val,
        show (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g).val.det =
          New.locMap (algebraMap F L) hw g.val.det by simp [Matrix.det_fin_two], hv_incl] at h2
      simpa [scalar_inv_mul_det] using h2
  · intro hg
    obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff g).mp hg
    rw [locCenter_sup_maxCompact_mem_iff]
    refine ⟨Units.map (New.locMap (algebraMap F L) hw).toMonoidHom z, ?_⟩
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom z))⁻¹ *
          Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) by
      rw [map_mul, map_inv, map_scalar_eq]]
    exact locMaxCompact_map_of_v_eq _ hv_incl hz

/-- Evaluation of the unit spherical test function on `scalar z · GL₂(𝓞_v)` for unramified `ω`. -/
theorem unram_testFn_unit_eq {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (hω : ∀ z : (New.LocField v)ˣ, Valued.v z.val = 1 → ω z = 1)
    {g : GL (Fin 2) (New.LocField v)} {z : (New.LocField v)ˣ}
    (hz : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ locMaxCompact v) :
    localDoubleCosetTestFn ω (locMaxCompact v) 1 g = (ω z : ℂ)⁻¹ := by
  have hex : ∃ z' : (New.LocField v)ˣ,
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z')⁻¹ * g ∈
        (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) * {1} *
          (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) :=
    ⟨z, (mem_doubleCoset_one_iff _ _).mpr hz⟩
  simp only [localDoubleCosetTestFn, hex, ↓reduceDIte]
  have hz' : (Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ * g ∈ locMaxCompact v :=
    (mem_doubleCoset_one_iff _ _).mp hex.choose_spec
  have hs_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) (hex.choose⁻¹ * z) ∈
      locMaxCompact v := by
    rw [show Matrix.GeneralLinearGroup.scalar (Fin 2) (hex.choose⁻¹ * z) =
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ * g) *
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g)⁻¹ by
      simp only [map_mul, map_inv]; group]
    exact mul_mem hz' (inv_mem hz)
  have hle : Valued.v (hex.choose⁻¹ * z).val ≤ 1 := by
    simpa [Matrix.GeneralLinearGroup.scalar] using ((locMaxCompact_mem_iff _).mp hs_mem).1 0 0
  have hinv_le : (Valued.v (hex.choose⁻¹ * z).val)⁻¹ ≤ 1 := by
    simpa [Matrix.GeneralLinearGroup.scalar] using ((locMaxCompact_mem_iff _).mp (inv_mem hs_mem)).1 0 0
  have hval : Valued.v (hex.choose⁻¹ * z).val = 1 := le_antisymm hle (le_of_not_gt fun hlt ↦ by
    have h1 := mul_lt_one_of_lt_of_le hlt hinv_le
    rw [mul_inv_cancel₀ (by simp)] at h1; exact lt_irrefl 1 h1)
  have hω_eq : ω hex.choose = ω z := by
    have h1 := hω _ hval; rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [hω_eq]

/-- Outside `Z_v ⊔ GL₂(𝓞_v)`, the unit spherical test function vanishes. -/
theorem unram_testFn_unit_eq_zero {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    {g : GL (Fin 2) (New.LocField v)} (hg : g ∉ locCenter v ⊔ locMaxCompact v) :
    localDoubleCosetTestFn ω (locMaxCompact v) 1 g = 0 := by
  have hneg : ¬∃ z : (New.LocField v)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) * {1} *
        (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) := fun ⟨z, hz⟩ ↦
    hg ((locCenter_sup_maxCompact_mem_iff g).mpr ⟨z, (mem_doubleCoset_one_iff _ _).mp hz⟩)
  simp only [localDoubleCosetTestFn, hneg, ↓reduceDIte]

/-- The unit spherical test function is invariant under conjugation by `Z_v ⊔ GL₂(𝓞_v)`. -/
theorem unram_testFn_unit_conj {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (hω : ∀ z : (New.LocField v)ˣ, Valued.v z.val = 1 → ω z = 1)
    (g k : GL (Fin 2) (New.LocField v)) (hk : k ∈ locCenter v ⊔ locMaxCompact v) :
    localDoubleCosetTestFn ω (locMaxCompact v) 1 (k⁻¹ * g * k) =
      localDoubleCosetTestFn ω (locMaxCompact v) 1 g := by
  by_cases hg : g ∈ locCenter v ⊔ locMaxCompact v
  · obtain ⟨c, hc⟩ := (locCenter_sup_maxCompact_mem_iff k).mp hk
    obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff g).mp hg
    set k₀ := (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * k
    have hconj : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (k⁻¹ * g * k) =
        k₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) * k₀ := by
      conv_lhs => rw [show k = Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀ by simp [k₀]]
      simpa using scalar_conj_eq z c c g k₀ k₀
    rw [unram_testFn_unit_eq ω hω (hconj ▸ mul_mem (mul_mem (inv_mem hc) hz) hc),
      unram_testFn_unit_eq ω hω hz]
  · have hconj_not : k⁻¹ * g * k ∉ locCenter v ⊔ locMaxCompact v := fun hmem ↦
      hg ((by group : g = k * (k⁻¹ * g * k) * k⁻¹) ▸ mul_mem (mul_mem hk hmem) (inv_mem hk))
    rw [unram_testFn_unit_eq_zero ω hconj_not, unram_testFn_unit_eq_zero ω hg]

/-- The lifted unit spherical test function is invariant under `σ_loc`-conjugation by
`Z_w ⊔ GL₂(𝓞_w)`. -/
theorem unram_testFn_unit_twisted_conj {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (g k : GL (Fin 2) (New.LocField w)) (hk : k ∈ locCenter w ⊔ locMaxCompact w) :
    localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1
        (k⁻¹ * g * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) k) =
      localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1 g := by
  let σ_loc := New.locMap σ.toRingHom hw_fix
  let ω := ω_u.comp (localNormAt hw)
  have hω : ∀ z : (New.LocField w)ˣ, Valued.v z.val = 1 → ω z = 1 := fun z hz ↦ by
    apply hω_unram; rw [unram_v_localNormAt hw hw_inert z, hz, one_pow]
  obtain ⟨c, hc⟩ := (locCenter_sup_maxCompact_mem_iff k).mp hk
  set k₀ := (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * k
  let σ_c : (New.LocField w)ˣ := Units.map σ_loc.toMonoidHom c
  have hk₀_σ : Matrix.GeneralLinearGroup.map σ_loc k₀ ∈ locMaxCompact w :=
    locMaxCompact_map_of_v_eq σ_loc (unram_v_sigma σ hw_fix) hc
  have hk_eq : k = Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀ := by simp [k₀]
  have hσ_k : Matrix.GeneralLinearGroup.map σ_loc k =
      Matrix.GeneralLinearGroup.scalar (Fin 2) σ_c * Matrix.GeneralLinearGroup.map σ_loc k₀ := by
    conv_lhs => rw [hk_eq, map_mul, map_scalar_eq]
  have hs_val : Valued.v (c⁻¹ * σ_c).val = 1 := by
    rw [Units.val_mul, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    change (Valued.v c.val)⁻¹ * Valued.v (σ_loc c.val) = 1
    rw [unram_v_sigma σ hw_fix c.val]; exact inv_mul_cancel₀ (by simp)
  have hs_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * σ_c) ∈ locMaxCompact w := by
    rw [locMaxCompact_mem_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact le_of_eq (by simpa [Matrix.GeneralLinearGroup.scalar] using hs_val)
      · simp [Matrix.GeneralLinearGroup.scalar]
      · simp [Matrix.GeneralLinearGroup.scalar]
      · exact le_of_eq (by simpa [Matrix.GeneralLinearGroup.scalar] using hs_val)
    · rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * σ_c)).val.det =
          (c⁻¹ * σ_c).val * (c⁻¹ * σ_c).val by simp [Matrix.GeneralLinearGroup.scalar, sq],
        Valuation.map_mul, hs_val, one_mul]
  by_cases hg : g ∈ locCenter w ⊔ locMaxCompact w
  · obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff g).mp hg
    have hconj : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
          (k⁻¹ * g * Matrix.GeneralLinearGroup.map σ_loc k) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * σ_c) *
          (k₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) *
            Matrix.GeneralLinearGroup.map σ_loc k₀) := by
      rw [hσ_k]; conv_lhs => rw [hk_eq]
      exact scalar_conj_eq z c σ_c g k₀ (Matrix.GeneralLinearGroup.map σ_loc k₀)
    have hmem : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
          (k⁻¹ * g * Matrix.GeneralLinearGroup.map σ_loc k) ∈ locMaxCompact w :=
      hconj ▸ mul_mem hs_mem (mul_mem (mul_mem (inv_mem hc) hz) hk₀_σ)
    rw [unram_testFn_unit_eq ω hω hmem, unram_testFn_unit_eq ω hω hz]
  · have hσk_mem : Matrix.GeneralLinearGroup.map σ_loc k ∈ locCenter w ⊔ locMaxCompact w :=
      hσ_k ▸ mul_mem (Subgroup.mem_sup_left ⟨σ_c, rfl⟩) (Subgroup.mem_sup_right hk₀_σ)
    have hconj_not : k⁻¹ * g * Matrix.GeneralLinearGroup.map σ_loc k ∉
        locCenter w ⊔ locMaxCompact w := fun hmem ↦
      hg ((by group : g = k * (k⁻¹ * g * Matrix.GeneralLinearGroup.map σ_loc k) *
        (Matrix.GeneralLinearGroup.map σ_loc k)⁻¹) ▸ mul_mem (mul_mem hk hmem) (inv_mem hσk_mem))
    rw [unram_testFn_unit_eq_zero ω hconj_not, unram_testFn_unit_eq_zero ω hg]

/-- Central equivariance of the unit spherical test function under scalar multiplication. -/
theorem unram_testFn_unit_scalar_mul {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (hω : ∀ z : (New.LocField v)ˣ, Valued.v z.val = 1 → ω z = 1)
    (z : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) :
    localDoubleCosetTestFn ω (locMaxCompact v) 1
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) =
      (ω z : ℂ)⁻¹ * localDoubleCosetTestFn ω (locMaxCompact v) 1 g := by
  by_cases hg : g ∈ locCenter v ⊔ locMaxCompact v
  · obtain ⟨c, hc⟩ := (locCenter_sup_maxCompact_mem_iff g).mp hg
    have hzc : (Matrix.GeneralLinearGroup.scalar (Fin 2) (z * c))⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) ∈ locMaxCompact v := by
      rwa [show (Matrix.GeneralLinearGroup.scalar (Fin 2) (z * c))⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * g by
        rw [map_mul, mul_inv_rev]; group]
    rw [unram_testFn_unit_eq ω hω hzc, unram_testFn_unit_eq ω hω hc, map_mul, Units.val_mul,
      mul_inv, mul_comm]
  · have hzg_not : Matrix.GeneralLinearGroup.scalar (Fin 2) z * g ∉
        locCenter v ⊔ locMaxCompact v := fun hmem ↦
      hg ((by group : g = (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g)) ▸
        mul_mem (inv_mem (Subgroup.mem_sup_left ⟨z, rfl⟩)) hmem)
    rw [unram_testFn_unit_eq_zero ω hzg_not, unram_testFn_unit_eq_zero ω hg, mul_zero]

end UnramTestFn

end Lib.HilbertGalois.BaseChange
