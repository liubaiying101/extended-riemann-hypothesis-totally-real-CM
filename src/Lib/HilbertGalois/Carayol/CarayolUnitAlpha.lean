module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.Carayol.CarayolPosSignNorm
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Weak-approximation normalization of `P.α` to a local unit at splitting primes `Q`

Using `New.strong_approximation` on `E_d = F(√-d)` (`d` prime `≡ 7 [MOD 8]`), conjugates the
uniform negative-sign polarization element `P₀.α` from `exists_carayol_posDef_neg_signs` to
`P.α = c · P₀.α · carayolStar c` (`c ∈ Bˣ`) that simultaneously preserves `sgn = -1` positivity
at all real places `τ` of `F` AND lies in `(localCarayolOrder 𝒪 d w)ˣ` at every finite place `w`
of `E_d` dividing a prime `q ∈ Q` with `New.chiK d q = 1`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix
open scoped Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section UnitAlpha

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- For `d` prime `≡ 7 [MOD 8]` and any prime `q` with `New.chiK d q = 1` (including `q = 2`),
there exists `b : ℤ` such that `(q : 𝓞 E_d)` divides `(β_d - b)(star β_d - b)` and `β_d - b` is
coprime to `star β_d - b` in `𝓞 E_d`. -/
theorem exists_carayol_split_root_at_prime {d q : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hq : q.Prime) (hchi : New.chiK d q = 1) :
    ∃ b : ℤ,
      ((q : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) := by
  classical
  have : Fact q.Prime := ⟨hq⟩; let E := cmCompositum F d; let β := carayolHalfInt F d; let c₀ : ℕ := (d + 1) / 4
  have hd_prime : d.Prime := Fact.out; have hd_ge7 : 7 ≤ d := by have := New.PrimeSevenModEight.mod_eight (d := d); omega
  have hqd_ne : q ≠ d := (New.chiK_cases d q).elim (fun ⟨h, h0⟩ ↦ by subst h; simp [hchi] at h0) And.left
  obtain ⟨u₁, -, -, -, hu₁_q, hq₁, -⟩ := quadField_splits_of_chiK_eq_one hchi
  have : CharP (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) q := u₁.charP_quotient hu₁_q; have : u₁.asIdeal.IsMaximal := u₁.isMaximal
  let : Field (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) := Ideal.Quotient.field u₁.asIdeal
  have : Finite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; change u₁.q ≠ 0; simp [hq₁, hq.ne_zero])
  let := Fintype.ofFinite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal); let f₁ : ZMod q →+* 𝓞 (New.QuadField d) ⧸ u₁.asIdeal := ZMod.castHom (dvd_refl q) _
  obtain ⟨k₀, hk₀⟩ := ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨f₁.injective, by
    rw [Fintype.card_eq_nat_card (α := 𝓞 (New.QuadField d) ⧸ u₁.asIdeal), ← Ideal.absNorm_eq_natCard, ZMod.card]; exact hq₁.symm⟩).2 (Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d))
  let b₀ : ℤ := k₀.val
  have hmem_k₀ : New.QuadField.betaK d - (b₀ : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, map_intCast, show (b₀ : 𝓞 (New.QuadField d) ⧸ u₁.asIdeal) = Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d) by simpa [f₁, b₀] using hk₀, sub_self]
  have hdvd_q0 : (q : ℤ) ∣ b₀ ^ 2 - b₀ + (c₀ : ℤ) := by
    have h_eq : ((b₀ ^ 2 - b₀ : ℤ) : 𝓞 (New.QuadField d)) + (c₀ : 𝓞 (New.QuadField d)) = (New.QuadField.betaK d - b₀) * (1 - New.QuadField.betaK d - b₀) := by
      rw [show (New.QuadField.betaK d - b₀) * (1 - New.QuadField.betaK d - b₀) = New.QuadField.betaK d * (1 - New.QuadField.betaK d) - b₀ * (New.QuadField.betaK d + (1 - New.QuadField.betaK d)) + b₀ ^ 2 by ring, New.QuadField.betaK_mul_one_sub d]; dsimp [c₀]; push_cast; ring
    rw [← CharP.intCast_eq_zero_iff (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) q, ← map_intCast (Ideal.Quotient.mk u₁.asIdeal), Ideal.Quotient.eq_zero_iff_mem, Int.cast_add, Int.cast_natCast, h_eq]; exact u₁.asIdeal.mul_mem_right _ hmem_k₀
  let b : ℤ := if (d : ℤ) ∣ 1 - 2 * b₀ then b₀ + q else b₀
  have hdvd_qb : (q : ℤ) ∣ b ^ 2 - b + (c₀ : ℤ) := by
    rcases hdvd_q0 with ⟨k, hk⟩; dsimp [b]; split_ifs; exacts [⟨k + 2 * b₀ + q - 1, by linear_combination hk⟩, ⟨k, hk⟩]
  have hndvd_d : ¬ (d : ℤ) ∣ 1 - 2 * b := by
    dsimp [b]; split_ifs with hdiv
    · intro hdiv'
      rcases (Nat.prime_iff_prime_int.mp hd_prime).dvd_or_dvd ((show 2 * (q : ℤ) = (1 - 2 * b₀) - (1 - 2 * (b₀ + q)) by ring) ▸ dvd_sub hdiv hdiv') with hd2 | hdq
      · exact absurd (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)) (by linarith)
      · exact hqd_ne ((hq.eq_one_or_self_of_dvd d (Int.natCast_dvd_natCast.mp hdq)).resolve_left (by linarith)).symm
    · exact hdiv
  let s : 𝓞 E := 2 * β - 1; have hs_sq : s ^ 2 = -(d : 𝓞 E) := Subtype.ext <| by
    have h2 := carayolHalfInt_two_mul_sub_one (F := F) d; change ((s : E) ^ 2) = -(d : E); rw [show (s : E) = 2 * (β : E) - 1 from rfl, h2, sqrtNegDGen_sq]
  have hβ_star : star β = 1 - β := carayolHalfInt_star d
  have hβ_mul : β * star β = (c₀ : 𝓞 E) := by
    apply Subtype.ext; apply mul_right_cancel₀ (by norm_num : (4 : E) ≠ 0)
    have hdiv : (c₀ : E) * 4 = (d : E) + 1 := by exact_mod_cast Nat.div_mul_cancel (New.QuadField.four_dvd_d_add_one d)
    have h2 := carayolHalfInt_two_mul_sub_one (F := F) d; have hcoe_star : star (β : E) = 1 - (β : E) := by rw [← New.coe_star_ringOfIntegers, hβ_star]; rfl
    change (β : E) * star (β : E) * 4 = (c₀ : E) * 4; rw [hcoe_star, hdiv]; linear_combination -(sqrtNegDGen_sq F d) - (2 * (β : E) - 1 + sqrtNegDGen F d) * h2
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hdvd_qb; refine ⟨(k : 𝓞 E), ?_⟩
    rw [show (β - b) * (star β - b) = β * star β - b * (β + star β) + b ^ 2 by ring, hβ_mul, hβ_star]
    have hkE : ((b ^ 2 - b + (c₀ : ℤ) : ℤ) : 𝓞 E) = (q : 𝓞 E) * (k : 𝓞 E) := by exact_mod_cast hk
    push_cast at hkE; linear_combination hkE
  · obtain ⟨u_z, v_z, huv⟩ := ((Nat.prime_iff_prime_int.mp hd_prime).coprime_iff_not_dvd.mpr hndvd_d).symm
    refine ⟨(u_z : 𝓞 E) - (v_z : 𝓞 E) * s, (u_z : 𝓞 E) + (v_z : 𝓞 E) * s, ?_⟩
    have huvE : (u_z : 𝓞 E) * (1 - 2 * (b : 𝓞 E)) + (v_z : 𝓞 E) * (d : 𝓞 E) = 1 := by exact_mod_cast huv
    have hsum : (β - b) + (star β - b) = 1 - 2 * (b : 𝓞 E) := by rw [hβ_star]; ring
    have hdiff : (β - b) - (star β - b) = s := by rw [hβ_star]; dsimp [s]; ring
    linear_combination (u_z : 𝓞 E) * hsum - (v_z : 𝓞 E) * s * hdiff - (v_z : 𝓞 E) * hs_sq + huvE

/-- Every place `w` over a splitting prime `q` (`chiK d q = 1`) satisfies `star w ≠ w`, and
`β_d - b ∈ w` holds for exactly one of `w` and `star w`. -/
theorem split_place_star_ne_and_xor {d q : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {b : ℤ}
    (hdvd : (q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {w : New.FinPlace (cmCompositum F d)} (hw : (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    star w ≠ w ∧
      ((carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) ↔
        carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∉ (star w).asIdeal) := by
  let _ := ‹NumberField.IsTotallyReal F›; let x := carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))
  have hstar_x : star x = star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)) := by simp [x, star_sub]
  have hmul : x * star x ∈ w.asIdeal := by obtain ⟨k, hk⟩ := hdvd; rw [hstar_x, hk]; exact w.asIdeal.mul_mem_right k hw
  have h_not_both : ¬ (x ∈ w.asIdeal ∧ star x ∈ w.asIdeal) := by
    rintro ⟨hx1, hx2⟩; obtain ⟨u, v, huv⟩ := hcop; rw [← hstar_x] at huv
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hx1) (w.asIdeal.mul_mem_left v hx2)))
  have hxor : x ∈ w.asIdeal ↔ x ∉ (star w).asIdeal := by
    rw [New.mem_star_place]; exact ⟨fun h1 h2 ↦ h_not_both ⟨h1, h2⟩, fun h2 ↦ (w.isPrime.mem_or_mem hmul).resolve_right h2⟩
  exact ⟨fun h ↦ iff_not_self (h ▸ hxor), hxor⟩

private lemma carayolStar_isUnit_conj {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (c : (carayolAlg D (cmCompositum F d))ˣ) :
    ∃ cs : (carayolAlg D (cmCompositum F d))ˣ, cs.val = carayolStar c.val ∧ (cs⁻¹ : _).val = carayolStar (c⁻¹ : _).val := by
  have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
  have h1 : carayolStar (1 : carayolAlg D (cmCompositum F d)) = 1 := by ext <;> simp [carayolStar]
  refine ⟨⟨carayolStar c.val, carayolStar (c⁻¹ : _).val,
    by rw [← carayolStar_mul ha hb, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1],
    by rw [← carayolStar_mul ha hb, ← Units.val_mul, mul_inv_cancel, Units.val_one, h1]⟩, rfl, rfl⟩

/-- Conjugating a Hermitian `P₀.α` by `c ∈ Bˣ` preserves `carayolStar`-Hermitianity, positivity of
`carayolInv`, and `PosDef` at all ramified real places `τ ≠ τ₀`. -/
theorem carayolPELDatum_conj_props {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (P₀ : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (c : (carayolAlg D (cmCompositum F d))ˣ)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P₀.α.val).PosDef) :
    let α' : carayolAlg D (cmCompositum F d) := c.val * P₀.α.val * carayolStar c.val
    IsUnit α' ∧ carayolStar α' = α' ∧
      (∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ α').PosDef) := by
  have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b; obtain ⟨cs, hcs, -⟩ := carayolStar_isUnit_conj d c
  refine ⟨(c.isUnit.mul P₀.α.isUnit).mul (hcs ▸ cs.isUnit), by rw [carayolStar_mul ha hb, carayolStar_mul ha hb, carayolStar_involutive, P₀.α_herm, mul_assoc], fun τ hτ ↦ ?_⟩
  have hhom := ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ); have hstar := ramQuatToMat_star (F := F) d (hindef.2 τ hτ) c.val; let C := ramQuatToMat F d τ c.val
  have hC : IsUnit C := ⟨⟨C, ramQuatToMat F d τ (c⁻¹ : _).val, by rw [← hhom.2.2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, hhom.1],
    by rw [← hhom.2.2.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, hhom.1]⟩, rfl⟩
  rw [show (-1 : ℂ) • ramQuatToMat F d τ (c.val * P₀.α.val * carayolStar c.val) = C * ((-1 : ℂ) • ramQuatToMat F d τ P₀.α.val) * star C by
    rw [hhom.2.2.1, hhom.2.2.1, hstar, ← star_eq_conjTranspose, mul_smul_comm, smul_mul_assoc]]; exact hC.posDef_star_right_conjugate_iff.mpr (hram τ hτ)

private lemma quatNrd_quatMap' {R S : Type*} [CommRing R] [CommRing S] {a b : R} (φ : R →+* S) (x : ℍ[R, a, b]) :
    quatNrd (quatMap φ x) = φ (quatNrd x) := by rcases x with ⟨_, _, _, _⟩; simp [quatNrd, quatMap]

private lemma localCarayolOrder_mem_of_v_le {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : carayolLocalAlg D (cmCompositum F d) w, Valued.v x.re ≤ Valued.v (M : New.LocField w) →
      Valued.v x.imI ≤ Valued.v (M : New.LocField w) → Valued.v x.imJ ≤ Valued.v (M : New.LocField w) → Valued.v x.imK ≤ Valued.v (M : New.LocField w) →
      x ∈ localCarayolOrder 𝒪 d w := by
  have hclear : ∀ e : carayolAlg D (cmCompositum F d), ∃ m : ℕ, 0 < m ∧ (m : ℤ) • e ∈ carayolOrder 𝒪 d := fun e ↦ by
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp (carayolOrder_span_rat 𝒪 d ▸ Submodule.mem_top : e ∈ Submodule.span ℚ _)
    let m : ℕ := ∏ y ∈ c.support, (c y).den
    have hm_mem : ∀ y ∈ c.support, ∃ z : ℤ, (m : ℚ) * c y = z := fun y hy ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun y ↦ (c y).den) hy
      refine ⟨(k : ℤ) * (c y).num, by calc (m : ℚ) * c y = ((c y).den * (k : ℚ)) * ((c y).num / (c y).den) := by rw [show (m : ℚ) = (c y).den * (k : ℚ) by exact_mod_cast hk, Rat.num_div_den]
        _ = ((k : ℤ) * (c y).num : ℤ) := by push_cast; field_simp [Nat.cast_ne_zero.mpr (c y).den_nz]⟩
    choose z hz using hm_mem; refine ⟨m, Finset.prod_pos fun y _ ↦ (c y).den_pos, ?_⟩
    rw [show (m : ℤ) • e = ∑ y ∈ c.support.attach, z y.1 y.2 • y.1 by
      calc (m : ℤ) • e = (m : ℚ) • ∑ y ∈ c.support, c y • y := by rw [← hc_sum]; norm_cast
        _ = ∑ y ∈ c.support, ((m : ℚ) * c y) • y := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ ↦ smul_smul _ _ _
        _ = ∑ y ∈ c.support.attach, z y.1 y.2 • y.1 := by rw [← Finset.sum_attach c.support (fun y ↦ ((m : ℚ) * c y) • y)]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hz y.1 y.2]; norm_cast]
    exact (carayolOrder 𝒪 d).toAddSubgroup.sum_mem fun y _ ↦ (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem (hc_supp (Finset.mem_coe.mpr y.2)) _
  obtain ⟨m₀, hm₀, h₀⟩ := hclear 1; obtain ⟨m₁, hm₁, h₁⟩ := hclear ⟨0, 1, 0, 0⟩; obtain ⟨m₂, hm₂, h₂⟩ := hclear ⟨0, 0, 1, 0⟩; obtain ⟨m₃, hm₃, h₃⟩ := hclear ⟨0, 0, 0, 1⟩
  let M := m₀ * m₁ * m₂ * m₃; have hM_pos : 0 < M := by positivity
  have hM_mul {e : carayolAlg D (cmCompositum F d)} {m : ℕ} (hm : m ∣ M) (he : (m : ℤ) • e ∈ carayolOrder 𝒪 d) : (M : ℤ) • e ∈ carayolOrder 𝒪 d := by
    obtain ⟨k, hk⟩ := hm; rw [show (M : ℤ) = (k : ℤ) * m by exact_mod_cast hk.trans (mul_comm m k), mul_smul]; exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem he k
  have hM0 := hM_mul ⟨m₁ * m₂ * m₃, by ring⟩ h₀; have hM1 := hM_mul ⟨m₀ * m₂ * m₃, by ring⟩ h₁; have hM2 := hM_mul ⟨m₀ * m₁ * m₃, by ring⟩ h₂; have hM3 := hM_mul ⟨m₀ * m₁ * m₂, by ring⟩ h₃
  refine ⟨M, hM_pos, fun x hx₀ hx₁ hx₂ hx₃ ↦ ?_⟩; have hM_ne : (M : New.LocField w) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let mkInt (y : New.LocField w) (hy : Valued.v y ≤ Valued.v (M : New.LocField w)) : New.LocInt w := ⟨y / (M : New.LocField w), by
    change Valued.v (y / (M : New.LocField w)) ≤ 1; rw [map_div₀, div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right hy zero_le).trans (mul_inv_cancel₀ (mt (Valuation.zero_iff Valued.v).mp hM_ne)).le⟩
  let emb := (carayolEvalAtE D (cmCompositum F d) w).comp (carayolDiagEmbE D (cmCompositum F d))
  let algLoc : New.LocInt w → carayolLocalAlg D (cmCompositum F d) w := algebraMap (New.LocField w) _ ∘ algebraMap (New.LocInt w) (New.LocField w)
  have hr (y : New.LocField w) (hy : Valued.v y ≤ Valued.v (M : New.LocField w)) : ((mkInt y hy : New.LocInt w) : New.LocField w) * (M : New.LocField w) = y := div_mul_cancel₀ y hM_ne
  have hev_m (a : cmCompositum F d) : New.evalAt w (algebraMap _ (New.𝔸f _) ((M : cmCompositum F d) * a)) = (M : New.LocField w) * New.evalAt w (algebraMap _ (New.𝔸f _) a) := by simp [map_mul, map_natCast]
  have hm_sc (a b c e : cmCompositum F d) : emb ((M : ℤ) • (⟨a, b, c, e⟩ : carayolAlg D _)) = ⟨(M : New.LocField w) * New.evalAt w (algebraMap _ _ a), (M : New.LocField w) * New.evalAt w (algebraMap _ _ b), (M : New.LocField w) * New.evalAt w (algebraMap _ _ c), (M : New.LocField w) * New.evalAt w (algebraMap _ _ e)⟩ := by
    rw [show (M : ℤ) • (⟨a, b, c, e⟩ : carayolAlg D _) = ⟨M * a, M * b, M * c, M * e⟩ by ext <;> simp]; exact QuaternionAlgebra.ext (hev_m a) (hev_m b) (hev_m c) (hev_m e)
  have h1 := hm_sc 1 0 0 0; have h2 := hm_sc 0 1 0 0; have h3 := hm_sc 0 0 1 0; have h4 := hm_sc 0 0 0 1; simp only [map_one, map_zero, mul_one, mul_zero] at h1 h2 h3 h4
  have hp0 (r m : New.LocField w) : (⟨r, 0, 0, 0⟩ : carayolLocalAlg D _ w) * ⟨m, 0, 0, 0⟩ = ⟨r * m, 0, 0, 0⟩ := by erw [QuaternionAlgebra.mk_mul_mk]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have hp1 (r m : New.LocField w) : (⟨r, 0, 0, 0⟩ : carayolLocalAlg D _ w) * ⟨0, m, 0, 0⟩ = ⟨0, r * m, 0, 0⟩ := by erw [QuaternionAlgebra.mk_mul_mk]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have hp2 (r m : New.LocField w) : (⟨r, 0, 0, 0⟩ : carayolLocalAlg D _ w) * ⟨0, 0, m, 0⟩ = ⟨0, 0, r * m, 0⟩ := by erw [QuaternionAlgebra.mk_mul_mk]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have hp3 (r m : New.LocField w) : (⟨r, 0, 0, 0⟩ : carayolLocalAlg D _ w) * ⟨0, 0, 0, m⟩ = ⟨0, 0, 0, r * m⟩ := by erw [QuaternionAlgebra.mk_mul_mk]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have hx_eq : x = algLoc (mkInt x.re hx₀) * emb ((M : ℤ) • 1) + algLoc (mkInt x.imI hx₁) * emb ((M : ℤ) • ⟨0, 1, 0, 0⟩) + algLoc (mkInt x.imJ hx₂) * emb ((M : ℤ) • ⟨0, 0, 1, 0⟩) + algLoc (mkInt x.imK hx₃) * emb ((M : ℤ) • ⟨0, 0, 0, 1⟩) := by
    have halg (r : New.LocInt w) : algLoc r = ⟨(r : New.LocField w), 0, 0, 0⟩ := rfl
    rw [show (1 : carayolAlg D (cmCompositum F d)) = ⟨1, 0, 0, 0⟩ from rfl, h1, h2, h3, h4, halg, halg, halg, halg, hp0 _ _, hp1 _ _, hp2 _ _, hp3 _ _, hr x.re hx₀, hr x.imI hx₁, hr x.imJ hx₂, hr x.imK hx₃]
    exact QuaternionAlgebra.ext (by change _ = x.re + 0 + 0 + 0; simp) (by change _ = 0 + x.imI + 0 + 0; simp) (by change _ = 0 + 0 + x.imJ + 0; simp) (by change _ = 0 + 0 + 0 + x.imK; simp)
  have hA (r : New.LocInt w) : algLoc r ∈ localCarayolOrder 𝒪 d w := Subring.subset_closure (Or.inl ⟨r, rfl⟩)
  have hE {b : carayolAlg D (cmCompositum F d)} (hb : b ∈ carayolOrder 𝒪 d) : emb b ∈ localCarayolOrder 𝒪 d w := Subring.subset_closure (Or.inr ⟨b, hb, rfl⟩)
  rw [hx_eq]; exact Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.mul_mem _ (hA _) (hE hM0)) (Subring.mul_mem _ (hA _) (hE hM1))) (Subring.mul_mem _ (hA _) (hE hM2))) (Subring.mul_mem _ (hA _) (hE hM3))

private lemma exists_localCarayolOrder_unit_nhds {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) :
    ∃ U₀ U₁ U₂ U₃ : Set (New.LocField w), IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen U₃ ∧
      (1 : New.LocField w) ∈ U₀ ∧ (0 : New.LocField w) ∈ U₁ ∧ (0 : New.LocField w) ∈ U₂ ∧ (0 : New.LocField w) ∈ U₃ ∧
      ∀ x : carayolLocalAlg D (cmCompositum F d) w, x.re ∈ U₀ → x.imI ∈ U₁ → x.imJ ∈ U₂ → x.imK ∈ U₃ →
        x ∈ localCarayolOrder 𝒪 d w ∧ quatNrd x ≠ 0 ∧ (quatNrd x)⁻¹ • star x ∈ localCarayolOrder 𝒪 d w := by
  obtain ⟨M, hM_pos, hM⟩ := localCarayolOrder_mem_of_v_le 𝒪 d w; let K := New.LocField w; let γ := Valued.v (M : K)
  have hγ : 0 < γ := lt_of_le_of_ne zero_le (Ne.symm (mt (Valuation.zero_iff Valued.v).mp (Nat.cast_ne_zero.mpr hM_pos.ne')))
  let B₀ : Set K := {y | Valued.v y < γ}; let B₁ : Set K := {y | Valued.v (y - 1) < γ}
  have hB₀ : B₀ ∈ nhds (0 : K) := (New.isOpen_v_lt w γ).mem_nhds (by simpa [B₀] using hγ); have hB₁ : B₁ ∈ nhds (1 : K) := ((New.isOpen_v_lt w γ).preimage (continuous_sub_right 1)).mem_nhds (by simpa [B₁] using hγ)
  let φ := (New.evalAt w).comp ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d)))
  let nrd4 : K × K × K × K → K := fun p ↦ p.1 ^ 2 - φ D.a * p.2.1 ^ 2 - φ D.b * p.2.2.1 ^ 2 + φ D.a * φ D.b * p.2.2.2 ^ 2
  have hnrd4_at : nrd4 (1, 0, 0, 0) = 1 := by simp [nrd4]
  have hcn : ContinuousAt nrd4 (1, 0, 0, 0) := by fun_prop
  have hci : ContinuousAt (fun p : K × K × K × K ↦ (nrd4 p)⁻¹) (1, 0, 0, 0) := (continuousAt_inv₀ (by rw [hnrd4_at]; exact one_ne_zero)).comp hcn
  have hprod : B₁ ×ˢ B₀ ×ˢ B₀ ×ˢ B₀ ∈ nhds ((1 : K), (0 : K), (0 : K), (0 : K)) := by rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]; exact Filter.prod_mem_prod hB₁ (Filter.prod_mem_prod hB₀ (Filter.prod_mem_prod hB₀ hB₀))
  have h_all := Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hprod ((hci.mul continuous_fst.continuousAt).preimage_mem_nhds (by simpa [hnrd4_at] using hB₁)))
    ((hci.neg.mul (continuous_fst.comp continuous_snd).continuousAt).preimage_mem_nhds (by simpa [hnrd4_at] using hB₀))) ((hci.neg.mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt).preimage_mem_nhds (by simpa [hnrd4_at] using hB₀)))
    ((hci.neg.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt).preimage_mem_nhds (by simpa [hnrd4_at] using hB₀))) (hcn.preimage_mem_nhds (((New.isOpen_v_lt w 1).preimage (continuous_sub_right 1)).mem_nhds (by simp [hnrd4_at])))
  rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq] at h_all; obtain ⟨U₀, hU₀, V₁, hV₁, hs1⟩ := Filter.mem_prod_iff.mp h_all; obtain ⟨U₁, hU₁, V₂, hV₂, hs2⟩ := Filter.mem_prod_iff.mp hV₁; obtain ⟨U₂, hU₂, U₃, hU₃, hs3⟩ := Filter.mem_prod_iff.mp hV₂
  obtain ⟨W₀, hW₀s, hW₀o, hW₀m⟩ := mem_nhds_iff.mp hU₀; obtain ⟨W₁, hW₁s, hW₁o, hW₁m⟩ := mem_nhds_iff.mp hU₁; obtain ⟨W₂, hW₂s, hW₂o, hW₂m⟩ := mem_nhds_iff.mp hU₂; obtain ⟨W₃, hW₃s, hW₃o, hW₃m⟩ := mem_nhds_iff.mp hU₃
  refine ⟨W₀, W₁, W₂, W₃, hW₀o, hW₁o, hW₂o, hW₃o, hW₀m, hW₁m, hW₂m, hW₃m, fun x hx₀ hx₁ hx₂ hx₃ ↦ ?_⟩
  have hp := hs1 (Set.mk_mem_prod (hW₀s hx₀) (hs2 (Set.mk_mem_prod (hW₁s hx₁) (hs3 (Set.mk_mem_prod (hW₂s hx₂) (hW₃s hx₃))))))
  have hnrd_eq : quatNrd x = nrd4 (x.re, x.imI, x.imJ, x.imK) := by
    rcases x with ⟨a, b, c, e⟩; change ((⟨a, b, c, e⟩ : carayolLocalAlg D (cmCompositum F d) w) * star ⟨a, b, c, e⟩).re = nrd4 (a, b, c, e); erw [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]; simp [φ, nrd4]; ring
  have hnrd_ne : quatNrd x ≠ 0 := fun h0 ↦ by have hv : Valued.v (nrd4 (x.re, x.imI, x.imJ, x.imK) - 1) < 1 := hp.2; rw [← hnrd_eq, h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hv; exact lt_irrefl 1 hv
  have hinv_im {q : K} (hq : Valued.v (-(nrd4 (x.re, x.imI, x.imJ, x.imK))⁻¹ * q) < γ) : Valued.v ((quatNrd x)⁻¹ * (-q) - 0) ≤ γ := by rw [← hnrd_eq] at hq; simpa [mul_neg, neg_mul] using le_of_lt hq
  have hx_diff : x - 1 ∈ localCarayolOrder 𝒪 d w := hM (x - 1) (le_of_lt (by simpa [B₁] using hp.1.1.1.1.1.1)) (le_of_lt (by simpa [B₀] using hp.1.1.1.1.1.2.1))
    (le_of_lt (by simpa [B₀] using hp.1.1.1.1.1.2.2.1)) (le_of_lt (by simpa [B₀] using hp.1.1.1.1.1.2.2.2))
  have hinv_diff : (quatNrd x)⁻¹ • star x - 1 ∈ localCarayolOrder 𝒪 d w := hM ((quatNrd x)⁻¹ • star x - 1)
    (by have h : Valued.v ((nrd4 (x.re, x.imI, x.imJ, x.imK))⁻¹ * x.re - 1) < γ := hp.1.1.1.1.2; rw [← hnrd_eq] at h; simpa [smul_eq_mul] using le_of_lt h)
    (by simpa [smul_eq_mul] using hinv_im hp.1.1.1.2) (by simpa [smul_eq_mul] using hinv_im hp.1.1.2) (by simpa [smul_eq_mul] using hinv_im hp.1.2)
  exact ⟨by simpa using (localCarayolOrder 𝒪 d w).add_mem hx_diff (localCarayolOrder 𝒪 d w).one_mem, hnrd_ne, by simpa using (localCarayolOrder 𝒪 d w).add_mem hinv_diff (localCarayolOrder 𝒪 d w).one_mem⟩

private lemma carayolPELDatum_conj_pos_split {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (P₀ : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (c : (carayolAlg D (cmCompositum F d))ˣ) (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P₀.α.val)).PosDef)
    (α_unit : (carayolAlg D (cmCompositum F d))ˣ) (hα_eq : α_unit.val = c.val * P₀.α.val * carayolStar c.val) :
    (∀ w : InfinitePlace (cmCompositum F d), IsPositiveInvAt α_unit w) ∧ (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α_unit.val)).PosDef := by
  have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b; obtain ⟨cs, hcs, hcs_inv⟩ := carayolStar_isUnit_conj d c
  have hα'_inv : (α_unit⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = (cs⁻¹ : _).val * (P₀.α⁻¹ : _).val * (c⁻¹ : _).val := by
    have h1 : α_unit.val * ((cs⁻¹ : _).val * (P₀.α⁻¹ : _).val * (c⁻¹ : _).val) = 1 := by
      rw [hα_eq, ← hcs]; calc (c.val * P₀.α.val * cs.val) * ((cs⁻¹ : _).val * (P₀.α⁻¹ : _).val * (c⁻¹ : _).val) = c.val * (P₀.α.val * (cs.val * (cs⁻¹ : _).val) * (P₀.α⁻¹ : _).val) * (c⁻¹ : _).val := by simp only [mul_assoc]
        _ = 1 := by simp
    rw [← one_mul ((cs⁻¹ : _).val * (P₀.α⁻¹ : _).val * (c⁻¹ : _).val), ← Units.val_one, ← inv_mul_cancel α_unit, Units.val_mul, mul_assoc, h1, mul_one]
  refine ⟨fun w x hx ↦ ?_, ?_⟩
  · let z := carayolStar c.val * x * (cs⁻¹ : _).val
    have hz_ne : z ≠ 0 := fun h0z ↦ hx <| by simpa [z, ← hcs, mul_assoc] using congrArg (fun y ↦ (cs⁻¹ : _).val * y * carayolStar c.val) h0z
    have hstar_z : carayolStar z = (c⁻¹ : _).val * carayolStar x * c.val := by rw [carayolStar_mul ha hb, carayolStar_mul ha hb, hcs_inv, carayolStar_involutive, carayolStar_involutive, mul_assoc]
    have hcsR : carayolStar c.val * (cs⁻¹ : _).val = 1 := by rw [← hcs, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hz_inv : z * carayolInv P₀.α z = (carayolStar c.val * (x * carayolInv α_unit x)) * (cs⁻¹ : _).val := by
      simp only [z, carayolInv, hstar_z, hα'_inv, hα_eq]
      calc (carayolStar c.val * x * (cs⁻¹ : _).val) * ((P₀.α⁻¹ : _).val * ((c⁻¹ : _).val * carayolStar x * c.val) * P₀.α.val) =
          carayolStar c.val * (x * ((cs⁻¹ : _).val * (P₀.α⁻¹ : _).val * (c⁻¹ : _).val) * carayolStar x * (c.val * P₀.α.val)) * (carayolStar c.val * (cs⁻¹ : _).val) := by rw [hcsR]; simp only [mul_assoc, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [show quatTrd (x * carayolInv α_unit x) = quatTrd (z * carayolInv P₀.α z) by
      rw [hz_inv, quatTrd_mul_comm (carayolStar c.val * (x * carayolInv α_unit x)), ← mul_assoc, ← hcs, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]]; exact P₀.α_pos w z hz_ne
  · have hs0 := splitQuatToMat_hom_and_trace (F := F) d e₀; have hstar0 := splitQuatToMat_star (F := F) d e₀ c.val; let J := sympJ0C; let C₀ := splitQuatToMat F d e₀ c.val; let M := J * C₀ * (-J)
    have hJ : J * (-J) = 1 ∧ (-J) * J = 1 := ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [J, sympJ0C], by ext i j; fin_cases i <;> fin_cases j <;> simp [J, sympJ0C]⟩
    have hJH : Jᴴ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, sympJ0C]
    have hM : IsUnit M := ⟨⟨M, J * splitQuatToMat F d e₀ (c⁻¹ : _).val * (-J),
      by rw [show M * (J * splitQuatToMat F d e₀ (c⁻¹ : _).val * (-J)) = J * (C₀ * ((-J) * J) * splitQuatToMat F d e₀ (c⁻¹ : _).val) * (-J) by simp only [M, mul_assoc], hJ.2, mul_one, ← hs0.2.2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, hs0.1, mul_one, hJ.1],
      by rw [show (J * splitQuatToMat F d e₀ (c⁻¹ : _).val * (-J)) * M = J * (splitQuatToMat F d e₀ (c⁻¹ : _).val * ((-J) * J) * C₀) * (-J) by simp only [M, mul_assoc], hJ.2, mul_one, ← hs0.2.2.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, hs0.1, mul_one, hJ.1]⟩, rfl⟩
    have hMs : star M = (-J) * C₀ᴴ * J := by rw [star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hJH, neg_neg]; simp [mul_assoc]
    rw [show ((-1 : ℂ) * Complex.I) • (J * splitQuatToMat F d e₀ α_unit.val) = M * (((-1 : ℂ) * Complex.I) • (J * splitQuatToMat F d e₀ P₀.α.val)) * star M by
      rw [hα_eq, hs0.2.2.1, hs0.2.2.1, hstar0, ← hMs, mul_smul_comm, smul_mul_assoc]; congr 1
      calc J * (C₀ * splitQuatToMat F d e₀ P₀.α.val * star M) = J * C₀ * ((-J) * J) * splitQuatToMat F d e₀ P₀.α.val * star M := by rw [hJ.2]; simp only [mul_assoc, mul_one]
        _ = M * (J * splitQuatToMat F d e₀ P₀.α.val) * star M := by simp only [M, mul_assoc]]; exact hM.posDef_star_right_conjugate_iff.mpr h0

/-- **Existence of a `Q`-unit Carayol PEL datum**: for any finite set `Q` of primes splitting in
`ℚ(√-d)`, there exists `P : CarayolPELDatum F D τ₀ E_d` with `P.γ = √(-d) · P.α`, uniform sign
`-1` positivity at all real places, and `P.α_w ∈ (localCarayolOrder 𝒪 d w)ˣ` at every place `w`
over every `q ∈ Q`. -/
theorem exists_carayolPELDatum_unit_at_primes {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) :
    ∃ P : CarayolPELDatum F D τ₀ (cmCompositum F d),
      P.γ.val = carayolTwistSkew F D d P.α ∧
      (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef ∧
      (∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef) ∧
      (∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) →
        carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) P.α.val) ∈
          localCarayolOrder 𝒪 d w ∧
        carayolEvalAtE D (cmCompositum F d) w
          (carayolDiagEmbE D (cmCompositum F d) (P.α⁻¹ : _).val) ∈
          localCarayolOrder 𝒪 d w) := by
  classical
  obtain ⟨P₀, hP₀_γ, hP₀_0, hP₀_ram⟩ := exists_carayol_posDef_neg_signs hindef d e₀
  by_cases hQ_ne : Q.Nonempty
  · let E := cmCompositum F d; have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
    have hb_ex : ∀ q, ∃ bz : ℤ, q ∈ Q → ((q : 𝓞 E) ∣ (carayolHalfInt F d - bz) * (star (carayolHalfInt F d) - bz)) ∧
        IsCoprime (carayolHalfInt F d - (bz : 𝓞 E)) (star (carayolHalfInt F d) - (bz : 𝓞 E)) := fun q ↦
      if hq : q ∈ Q then let ⟨bz, h1, h2⟩ := exists_carayol_split_root_at_prime (F := F) (hQ q hq).1 (hQ q hq).2; ⟨bz, fun _ ↦ ⟨h1, h2⟩⟩ else ⟨0, fun h ↦ absurd h hq⟩
    choose b hb_spec using hb_ex
    have hWQ_fin : {w : New.FinPlace E | ∃ q ∈ Q, (q : 𝓞 E) ∈ w.asIdeal}.Finite := by
      have hbi : (⋃ q ∈ (Q : Set ℕ), {w : New.FinPlace E | (q : 𝓞 E) ∈ w.asIdeal}).Finite :=
        Q.finite_toSet.biUnion fun q hq ↦ by have : NeZero q := ⟨(hQ q hq).1.ne_zero⟩; exact New.finite_natCast_mem (K := E) q
      convert hbi using 1; ext w; simp
    let WFin := hWQ_fin.toFinset; obtain ⟨q₀, hq₀⟩ := hQ_ne; have : Fact q₀.Prime := ⟨(hQ q₀ hq₀).1⟩; obtain ⟨w₀, -⟩ := New.FinPlace.exists_natCast_mem E q₀
    let SPlus : Set (New.FinPlace E) := {w | ∃ q ∈ Q, (q : 𝓞 E) ∈ w.asIdeal ∧ carayolHalfInt F d - (b q : 𝓞 E) ∈ w.asIdeal}
    have hq_uniq : ∀ (w : New.FinPlace E) {q₁ q₂ : ℕ}, q₁ ∈ Q → q₂ ∈ Q → (q₁ : 𝓞 E) ∈ w.asIdeal → (q₂ : 𝓞 E) ∈ w.asIdeal → q₁ = q₂ := fun w q₁ q₂ h1 h2 hw1 hw2 ↦ by
      by_contra hne; obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp (hQ q₁ h1).1).coprime_iff_not_dvd.mpr
        (fun hdvd ↦ hne ((hQ q₂ h2).1.eq_one_or_self_of_dvd q₁ (Int.natCast_dvd_natCast.mp hdvd) |>.resolve_left (hQ q₁ h1).1.ne_one))
      have huvE : (u : 𝓞 E) * (q₁ : 𝓞 E) + (v : 𝓞 E) * (q₂ : 𝓞 E) = 1 := by exact_mod_cast huv
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huvE ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw1) (w.asIdeal.mul_mem_left _ hw2)))
    have hstar_xor : ∀ w ∈ WFin, star w ≠ w ∧ (w ∈ SPlus ↔ star w ∉ SPlus) := fun w hw ↦ by
      obtain ⟨q, hq, hqw⟩ := hWQ_fin.mem_toFinset.mp hw; obtain ⟨hneq, hxor⟩ := split_place_star_ne_and_xor (hb_spec q hq).1 (hb_spec q hq).2 hqw
      have hqw_s : (q : 𝓞 E) ∈ (star w).asIdeal := New.mem_star_place.mpr (by simpa using hqw)
      refine ⟨hneq, ⟨?_, fun hnot ↦ ⟨q, hq, hqw, hxor.mpr fun hb_s ↦ hnot ⟨q, hq, hqw_s, hb_s⟩⟩⟩⟩
      rintro ⟨q', hq', hq'w, hb'⟩ ⟨q'', hq'', hq''s, hb''⟩; rw [hq_uniq w hq' hq hq'w hqw] at hb'; rw [hq_uniq (star w) hq'' hq hq''s hqw_s] at hb''; exact (hxor.mp hb') hb''
    let s : New.𝔸f E := New.idem SPlus; let t : carayolAdelicAlg D E := ⟨s, 0, 0, 0⟩ * carayolDiagEmbE D E (P₀.α⁻¹ : _).val + ⟨1 - s, 0, 0, 0⟩
    have h_ev (w : New.FinPlace E) (z : New.𝔸f E) : carayolEvalAtE D E w ⟨z, 0, 0, 0⟩ = ⟨New.evalAt w z, 0, 0, 0⟩ := rfl
    have ht_eval : ∀ w ∈ WFin, carayolEvalAtE D E w (t * carayolDiagEmbE D E P₀.α.val * carayolStarAdelic t) = 1 := fun w hw ↦ by
      have hadd : ∀ a b : carayolAdelicAlg D E, carayolStarAdelic (a + b) = carayolStarAdelic a + carayolStarAdelic b :=
        fun a b ↦ by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, add_comm]
      have ht_star : carayolStarAdelic t = carayolDiagEmbE D E (P₀.α⁻¹ : _).val * ⟨star s, 0, 0, 0⟩ + ⟨1 - star s, 0, 0, 0⟩ := by
        rw [show t = ⟨s, 0, 0, 0⟩ * carayolDiagEmbE D E (P₀.α⁻¹ : _).val + ⟨1 - s, 0, 0, 0⟩ from rfl, hadd, carayolStarAdelic_mul P₀.star_base,
          show carayolStarAdelic (⟨s, 0, 0, 0⟩ : carayolAdelicAlg D E) = ⟨star s, 0, 0, 0⟩ by ext <;> simp [carayolStarAdelic],
          show carayolStarAdelic (⟨1 - s, 0, 0, 0⟩ : carayolAdelicAlg D E) = ⟨1 - star s, 0, 0, 0⟩ by ext <;> simp [carayolStarAdelic],
          carayolStarAdelic_diagEmbE, carayolStar_inv ha hb P₀.α_herm]
      have hq1 : (⟨1, 0, 0, 0⟩ : carayolLocalAlg D E w) = 1 := rfl; have hq0 : (⟨0, 0, 0, 0⟩ : carayolLocalAlg D E w) = 0 := rfl
      rw [map_mul, map_mul, show carayolEvalAtE D E w t = ⟨New.evalAt w s, 0, 0, 0⟩ * carayolEvalAtE D E w (carayolDiagEmbE D E (P₀.α⁻¹ : _).val) + ⟨New.evalAt w (1 - s), 0, 0, 0⟩ by simp only [t, map_add, map_mul, h_ev],
        ht_star, map_add, map_mul, h_ev, h_ev]
      by_cases hwS : w ∈ SPlus
      · have hs1 : New.evalAt w s = 1 := New.idem_of_mem hwS; have hs2 : New.evalAt w (star s) = 0 := by rw [New.star_idem]; exact New.idem_of_notMem ((hstar_xor w hw).2.mp hwS)
        rw [hs1, show New.evalAt w (1 - s) = 0 by rw [map_sub, map_one, hs1, sub_self], hs2, show New.evalAt w (1 - star s) = 1 by rw [map_sub, map_one, hs2, sub_zero], hq1, hq0]
        simp only [one_mul, add_zero, mul_zero, zero_add, mul_one]; rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
      · have hs1 : New.evalAt w s = 0 := New.idem_of_notMem hwS; have hs2 : New.evalAt w (star s) = 1 := by rw [New.star_idem]; exact New.idem_of_mem (by_contra fun h ↦ hwS ((hstar_xor w hw).2.mpr h))
        rw [hs1, show New.evalAt w (1 - s) = 1 by rw [map_sub, map_one, hs1, sub_zero], hs2, show New.evalAt w (1 - star s) = 0 by rw [map_sub, map_one, hs2, sub_self], hq1, hq0]
        simp only [zero_mul, zero_add, one_mul, mul_one, add_zero]; rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
    let toAd : New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E → carayolAdelicAlg D E := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
    let conjProd : New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E → carayolAdelicAlg D E := fun p ↦ toAd p * carayolDiagEmbE D E P₀.α.val * carayolStarAdelic (toAd p)
    let ContC (f : New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E → carayolAdelicAlg D E) : Prop :=
      Continuous (fun p ↦ (f p).re) ∧ Continuous (fun p ↦ (f p).imI) ∧ Continuous (fun p ↦ (f p).imJ) ∧ Continuous (fun p ↦ (f p).imK)
    let φa := algebraMap E (New.𝔸f E) (algebraMap F E D.a); let φb := algebraMap E (New.𝔸f E) (algebraMap F E D.b)
    have hre (a b : carayolAdelicAlg D E) : (a * b).re = a.re * b.re + φa * a.imI * b.imI + φb * a.imJ * b.imJ - φa * φb * a.imK * b.imK := by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; simp [φa, φb]
    have himI (a b : carayolAdelicAlg D E) : (a * b).imI = a.re * b.imI + a.imI * b.re - φb * a.imJ * b.imK + φb * a.imK * b.imJ := by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; simp [φb]
    have himJ (a b : carayolAdelicAlg D E) : (a * b).imJ = a.re * b.imJ + φa * a.imI * b.imK + a.imJ * b.re - φa * a.imK * b.imI := by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; simp [φa]
    have himK (a b : carayolAdelicAlg D E) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; simp
    have hmulC {f g : New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E → carayolAdelicAlg D E} (hf : ContC f) (hg : ContC g) : ContC (fun p ↦ f p * g p) := by
      have hf0 := hf.1; have hf1 := hf.2.1; have hf2 := hf.2.2.1; have hf3 := hf.2.2.2; have hg0 := hg.1; have hg1 := hg.2.1; have hg2 := hg.2.2.1; have hg3 := hg.2.2.2
      refine ⟨by simp_rw [hre]; fun_prop, by simp_rw [himI]; fun_prop, by simp_rw [himJ]; fun_prop, by simp_rw [himK]; fun_prop⟩
    have htoAdC : ContC toAd := ⟨continuous_fst, continuous_fst.comp continuous_snd, continuous_fst.comp (continuous_snd.comp continuous_snd), continuous_snd.comp (continuous_snd.comp continuous_snd)⟩
    have hconjC : ContC conjProd := hmulC (hmulC htoAdC ⟨continuous_const, continuous_const, continuous_const, continuous_const⟩) ⟨htoAdC.1.star, htoAdC.2.1.star.neg, htoAdC.2.2.1.star.neg, htoAdC.2.2.2.star.neg⟩
    have hqmap (w : New.FinPlace E) (z : carayolAdelicAlg D E) : New.evalAt w (quatNrd z) = quatNrd (carayolEvalAtE D E w z) := (quatNrd_quatMap' (New.evalAt w) z).symm
    have hqdiag (z : carayolAlg D E) : algebraMap E (New.𝔸f E) (quatNrd z) = quatNrd (carayolDiagEmbE D E z) := (quatNrd_quatMap' (algebraMap E (New.𝔸f E)) z).symm
    have h_nrd_t : New.evalAt w₀ (quatNrd t) ≠ 0 := by
      have hq1 : (⟨1, 0, 0, 0⟩ : carayolLocalAlg D E w₀) = 1 := rfl; have hq0 : (⟨0, 0, 0, 0⟩ : carayolLocalAlg D E w₀) = 0 := rfl
      have ht_w0 : carayolEvalAtE D E w₀ t = if w₀ ∈ SPlus then carayolEvalAtE D E w₀ (carayolDiagEmbE D E (P₀.α⁻¹ : _).val) else 1 := by
        simp only [t, map_add, map_mul, h_ev]; by_cases h0 : w₀ ∈ SPlus
        · have hs1 : New.evalAt w₀ s = 1 := New.idem_of_mem h0; rw [hs1, show New.evalAt w₀ (1 - s) = 0 by rw [map_sub, map_one, hs1, sub_self], hq1, hq0]; simp [h0]
        · have hs1 : New.evalAt w₀ s = 0 := New.idem_of_notMem h0; rw [hs1, show New.evalAt w₀ (1 - s) = 1 by rw [map_sub, map_one, hs1, sub_zero], hq1, hq0]; simp [h0]
      rw [hqmap, ht_w0]; split_ifs
      · have hne : quatNrd (P₀.α⁻¹ : _).val ≠ 0 := fun h0 ↦ by
          have h1 : quatNrd (P₀.α⁻¹ : _).val * quatNrd P₀.α.val = 1 := by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          rw [h0, zero_mul] at h1; exact zero_ne_one h1
        rw [← hqmap, ← hqdiag]; exact (map_ne_zero_iff _ (RingHom.injective ((New.evalAt w₀).comp (algebraMap E (New.𝔸f E))))).mpr hne
      · rw [map_one]; exact one_ne_zero
    let t_tup : New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E := (t.re, t.imI, t.imJ, t.imK)
    have h_w_nhd : ∀ w : New.FinPlace E, ∃ O_w : Set (New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E), IsOpen O_w ∧ (w ∈ WFin → t_tup ∈ O_w) ∧
        (∀ p ∈ O_w, carayolEvalAtE D E w (conjProd p) ∈ localCarayolOrder 𝒪 d w ∧ quatNrd (carayolEvalAtE D E w (conjProd p)) ≠ 0 ∧ (quatNrd (carayolEvalAtE D E w (conjProd p)))⁻¹ • star (carayolEvalAtE D E w (conjProd p)) ∈ localCarayolOrder 𝒪 d w) := fun w ↦ by
      obtain ⟨U₀, U₁, U₂, U₃, hU₀o, hU₁o, hU₂o, hU₃o, hU₀m, hU₁m, hU₂m, hU₃m, hUw⟩ := exists_localCarayolOrder_unit_nhds 𝒪 d w
      refine ⟨((fun p ↦ New.evalAt w (conjProd p).re) ⁻¹' U₀) ∩ ((fun p ↦ New.evalAt w (conjProd p).imI) ⁻¹' U₁) ∩ ((fun p ↦ New.evalAt w (conjProd p).imJ) ⁻¹' U₂) ∩ ((fun p ↦ New.evalAt w (conjProd p).imK) ⁻¹' U₃),
        (((hU₀o.preimage ((New.continuous_evalAt w).comp hconjC.1)).inter (hU₁o.preimage ((New.continuous_evalAt w).comp hconjC.2.1))).inter (hU₂o.preimage ((New.continuous_evalAt w).comp hconjC.2.2.1))).inter (hU₃o.preimage ((New.continuous_evalAt w).comp hconjC.2.2.2)),
        fun hw ↦ ⟨⟨⟨by change New.evalAt w (conjProd t_tup).re ∈ U₀; rw [show New.evalAt w (conjProd t_tup).re = 1 from congrArg QuaternionAlgebra.re (ht_eval w hw)]; exact hU₀m,
          by change New.evalAt w (conjProd t_tup).imI ∈ U₁; rw [show New.evalAt w (conjProd t_tup).imI = 0 from congrArg QuaternionAlgebra.imI (ht_eval w hw)]; exact hU₁m⟩,
          by change New.evalAt w (conjProd t_tup).imJ ∈ U₂; rw [show New.evalAt w (conjProd t_tup).imJ = 0 from congrArg QuaternionAlgebra.imJ (ht_eval w hw)]; exact hU₂m⟩,
          by change New.evalAt w (conjProd t_tup).imK ∈ U₃; rw [show New.evalAt w (conjProd t_tup).imK = 0 from congrArg QuaternionAlgebra.imK (ht_eval w hw)]; exact hU₃m⟩,
        fun p hp ↦ hUw _ hp.1.1.1 hp.1.1.2 hp.1.2 hp.2⟩
    choose O_w hO_open ht_Ow hO_prop using h_w_nhd
    let nrd_t := New.evalAt w₀ (quatNrd t); let O_nrd : Set (New.𝔸f E × New.𝔸f E × New.𝔸f E × New.𝔸f E) := {p | Valued.v (New.evalAt w₀ (quatNrd (toAd p)) - nrd_t) < Valued.v nrd_t}
    have hO_nrd_open : IsOpen O_nrd := ((New.isOpen_v_lt w₀ (Valued.v nrd_t)).preimage (continuous_sub_right nrd_t)).preimage ((New.continuous_evalAt w₀).comp (hmulC htoAdC
      ⟨by rw [show (fun p ↦ (star (toAd p)).re) = (fun p ↦ (toAd p).re) by funext p; simp]; exact htoAdC.1, htoAdC.2.1.neg, htoAdC.2.2.1.neg, htoAdC.2.2.2.neg⟩).1)
    have ht_nrd : t_tup ∈ O_nrd := by change Valued.v (New.evalAt w₀ (quatNrd t) - nrd_t) < Valued.v nrd_t; rw [sub_self, map_zero]; exact lt_of_le_of_ne zero_le (Ne.symm (mt (Valuation.zero_iff Valued.v).mp h_nrd_t))
    obtain ⟨⟨c₀, c₁, c₂, c₃⟩, hc_mem⟩ := (New.denseRange_algebraMap_finAdele.prodMap (New.denseRange_algebraMap_finAdele.prodMap (New.denseRange_algebraMap_finAdele.prodMap New.denseRange_algebraMap_finAdele))).exists_mem_open
      (hO_nrd_open.inter (isOpen_biInter_finset fun w _ ↦ hO_open w)) ⟨t_tup, ht_nrd, Set.mem_iInter₂.mpr ht_Ow⟩
    let c_val : carayolAlg D E := ⟨c₀, c₁, c₂, c₃⟩
    have hc_nrd : quatNrd c_val ≠ 0 := fun h0 ↦ by
      have hv := hc_mem.1; dsimp only [Prod.map, O_nrd, Set.mem_ofPred_eq] at hv
      have h_eq : New.evalAt w₀ (quatNrd (toAd ((c₀ : New.𝔸f E), (c₁ : New.𝔸f E), (c₂ : New.𝔸f E), (c₃ : New.𝔸f E)))) = (New.evalAt w₀).comp (algebraMap E (New.𝔸f E)) (quatNrd c_val) := by change New.evalAt w₀ (quatNrd (carayolDiagEmbE D E c_val)) = _; rw [← hqdiag]; rfl
      rw [h_eq, h0, map_zero, zero_sub, Valuation.map_neg] at hv; exact lt_irrefl (Valued.v nrd_t) hv
    have hc_inv_step {R : Type} [Field R] {a' b' : R} {n : R} (hn : n ≠ 0) : n⁻¹ • ((n : R) : ℍ[R, a', b']) = 1 := by rw [← QuaternionAlgebra.coe_smul, smul_eq_mul, inv_mul_cancel₀ hn, QuaternionAlgebra.coe_one]
    let c : (carayolAlg D E)ˣ := ⟨c_val, (quatNrd c_val)⁻¹ • star c_val, by rw [mul_smul_comm, c_val.mul_star_eq_coe]; exact hc_inv_step hc_nrd, by rw [smul_mul_assoc, (IsStarNormal.star_comm_self (x := c_val)).eq, c_val.mul_star_eq_coe]; exact hc_inv_step hc_nrd⟩
    obtain ⟨hα'_unit, hα'_herm, hα'_ram⟩ := carayolPELDatum_conj_props hindef d P₀ c hP₀_ram; let α_unit := hα'_unit.unit; have hα_herm : carayolStar α_unit.val = α_unit.val := hα'_herm
    obtain ⟨hα'_pos, hα'_0⟩ := carayolPELDatum_conj_pos_split d e₀ P₀ c hP₀_0 α_unit rfl; obtain ⟨hγ_unit, hγ_skew⟩ := carayolTwistSkew_isUnit_and_skew d hα_herm
    refine ⟨⟨P₀.finrank_eq_two, P₀.star_base, α_unit, hα_herm, hα'_pos, hγ_unit.unit, hγ_skew⟩, rfl, hα'_0, hα'_ram, fun w hw ↦ ?_⟩
    have hconj_eq : conjProd ((c₀ : New.𝔸f E), (c₁ : New.𝔸f E), (c₂ : New.𝔸f E), (c₃ : New.𝔸f E)) = carayolDiagEmbE D E α_unit.val := by
      change carayolDiagEmbE D E c_val * carayolDiagEmbE D E P₀.α.val * carayolStarAdelic (carayolDiagEmbE D E c_val) = _; rw [carayolStarAdelic_diagEmbE, ← map_mul, ← map_mul]; rfl
    have hcO := Set.mem_iInter₂.mp hc_mem.2 w (hWQ_fin.mem_toFinset.mpr hw); dsimp only [Prod.map] at hcO; obtain ⟨hmem, hnrd, hinv⟩ := hO_prop w _ hcO; rw [hconj_eq] at hmem hnrd hinv
    let x := carayolEvalAtE D E w (carayolDiagEmbE D E α_unit.val); let y := carayolEvalAtE D E w (carayolDiagEmbE D E (α_unit⁻¹ : _).val)
    have hyx : y * x = 1 := by rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
    have hx_inv : x * ((quatNrd x)⁻¹ • star x) = 1 := by rw [mul_smul_comm, x.mul_star_eq_coe]; exact hc_inv_step hnrd
    have hy_eq : y = (quatNrd x)⁻¹ • star x := by rw [← mul_one y, ← hx_inv, ← mul_assoc, hyx, one_mul]
    exact ⟨hmem, by change y ∈ localCarayolOrder 𝒪 d w; exact hy_eq ▸ hinv⟩
  · refine ⟨P₀, hP₀_γ, hP₀_0, hP₀_ram, fun w ⟨q, hq, _⟩ ↦ False.elim (hQ_ne ⟨q, hq⟩)⟩

end UnitAlpha

end Lib.HilbertGalois.Carayol
