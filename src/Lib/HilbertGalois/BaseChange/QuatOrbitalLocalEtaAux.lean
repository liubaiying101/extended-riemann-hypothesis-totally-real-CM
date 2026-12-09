module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticSplitAux
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildNormTransfer
import Lib.HilbertGalois.BaseChange.LocalWildSplitSide
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange

/-! # Local `η`-twist extraction and twisted-norm criteria at wild and inert places -/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalEtaAux

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- Wild-place `η`-twist extraction and local twisted-norm criterion for `locWildLevel` and
`diag(x^M, 1)`. -/
theorem localEtaAux_wild_place {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hw_q : w.q = u.q) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {r' M : ℕ} (hr' : 0 < r') (hM : r' ≤ M)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {x_L : (New.LocField w)ˣ} (hx_L : localNormAt hw x_L = x) {U₂ : Subgroup (New.LocField u)ˣ}
    (hU₂_unit : ∀ t ∈ U₂, Valued.v (t : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ t : (New.LocField u)ˣ, t ∈ U₂ ∧ (t : New.LocField u) = z)
    (hU₂_H : U₂ ≤ (localNormAt hw).range) (ω_u η_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_u : ∀ t ∈ U₂, ω_u t = 1)
    (hη_u : ∀ t : (New.LocField u)ˣ, η_u t = 1 ↔ t ∈ (localNormAt hw).range)
    (γ_u : GL (Fin 2) (New.LocField u))
    (hO_ne : ∃ i : Fin p,
      let K' := locWildLevel u r' (localNormAt hw).range U₂ hU₂_unit hU₂_cong
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) K'
        (localDoubleCosetTestFn (ω_u * η_u ^ i.1) K' (TauCeti.diagGL ![x ^ M, 1])) γ_u ≠ 0) :
    let K' := locWildLevel u r' (localNormAt hw).range U₂ hU₂_unit hU₂_cong
    ∃ z_u : (New.LocField u)ˣ,
      (∀ i : Fin p,
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) K'
          (localDoubleCosetTestFn (ω_u * η_u ^ i.1) K' (TauCeti.diagGL ![x ^ M, 1])) γ_u =
        ((η_u z_u : ℂˣ) : ℂ)⁻¹ ^ i.1 *
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) K'
            (localDoubleCosetTestFn ω_u K' (TauCeti.diagGL ![x ^ M, 1])) γ_u) ∧
      ∀ a : (New.LocField u)ˣ, a * z_u ∈ (localNormAt hw).range ↔
        ∃ δ_w : GL (Fin 2) (New.LocField w), IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p
          δ_w (Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ_u) := by
  intro K'; obtain ⟨i₀, hi₀⟩ := hO_ne
  obtain ⟨q, hq_ne⟩ : ∃ q : DoubleCoset.Quotient (locCentralizer γ_u : Set _)
      ((locCenter u ⊔ K' : Subgroup _) : Set _),
      localDoubleCosetTestFn (ω_u * η_u ^ i₀.1) K' (TauCeti.diagGL ![x ^ M, 1]) (q.out⁻¹ * γ_u * q.out) ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hi₀ <| finsum_eq_zero_of_forall_eq_zero fun q ↦ by rw [hnone q, mul_zero]
  obtain ⟨y, a₁, b₁, hy, hab, habH⟩ := wild_split_of_testFn_ne_zero hr' hM hx hU₂_unit hU₂_cong hU₂_H hq_ne
  refine ⟨b₁, fun i ↦ ?_, fun a ↦ ?_⟩
  · have hωi : ∀ t ∈ U₂, (ω_u * η_u ^ i.1) t = 1 := fun t ht ↦ by simp [hω_u t ht, (hη_u t).mpr (hU₂_H ht)]
    rw [wild_split_orbital_sum hr' hM hx hU₂_unit hU₂_cong hU₂_H hωi rfl hy hab habH,
      wild_split_orbital_sum hr' hM hx hU₂_unit hU₂_cong hU₂_H hω_u rfl hy hab habH]
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, mul_inv, inv_pow]; ring
  · have hy_a : y⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ_u) * y = TauCeti.diagGL ![a * a₁, a * b₁] := by
      rw [← mul_assoc, (Matrix.GeneralLinearGroup.scalar_commute a y⁻¹).symm, mul_assoc, mul_assoc,
        ← mul_assoc y⁻¹ γ_u y, hy, ← TauCeti.diagGL_const, ← map_mul]; congr 1; funext j; fin_cases j <;> simp
    have hab_a : Valued.v ((a * a₁) * (a * b₁)⁻¹ * x⁻¹ ^ M).val = 1 := (Units.ext <| by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; field_simp :
        (a * a₁) * (a * b₁)⁻¹ * x⁻¹ ^ M = a₁ * b₁⁻¹ * x⁻¹ ^ M) ▸ hab
    refine ⟨fun ha_mem ↦ ?_, fun ⟨δ_w, hnorm⟩ ↦ ?_⟩
    · have ha₁_mem : a * a₁ ∈ (localNormAt hw).range := by
        rw [(Units.ext (by simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; field_simp; simp) :
          a * a₁ = (a₁ * b₁⁻¹ * x⁻¹ ^ M) * (a * b₁) * x ^ M)]
        exact mul_mem (mul_mem habH ha_mem) (pow_mem (⟨x_L, hx_L⟩ : x ∈ (localNormAt hw).range) M)
      obtain ⟨β₁, hβ₁⟩ := ha₁_mem; obtain ⟨β₂, hβ₂⟩ := ha_mem
      refine ⟨TauCeti.diagGL ![β₁, β₂], (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) y)⁻¹, ?_⟩
      rw [locTwistedNorm_diagGL hw hp hdeg σ hσ_ord hw_fix β₁ β₂, hβ₁, hβ₂, ← hy_a, map_mul, map_mul, map_inv, inv_inv]; group
    · obtain ⟨_, _, β₂, _, hβ₂, _, _⟩ :=
        isLocalNormAt_twisted_diag_of_split hw hw_q hp hdeg σ hσ_ord hw_fix hx hx_L (lt_of_lt_of_le hr' hM) hnorm hy_a hab_a
      exact ⟨β₂, hβ₂⟩

open scoped AdicCompletionExtension ValuativeRel in
private lemma inert_norm_det_one_elliptic_inert {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (γ : GL (Fin 2) (New.LocField u))
    (hdet : Valued.v γ.val.det = 1) (htr : Valued.v γ.val.trace ≤ 1)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (hellip_w : ∀ μ : New.LocField w,
      μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ +
        New.locMap (algebraMap F L) hw γ.val.det ≠ 0) :
    ∃ δ_w : GL (Fin 2) (New.LocField w),
      IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w γ := by
  rcases hw with rfl
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩; have : Finite (𝓞 F ⧸ (w.below F).asIdeal) := Ring.HasFiniteQuotients.finiteQuotient (w.below F).ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let K_u := New.LocField (w.below F); let K_w := New.LocField w
  let ι := New.locMap (algebraMap F L) (rfl : w.below F = w.below F); let σ_loc := New.locMap σ.toRingHom hw_fix
  have h_map : ι = algebraMap K_u K_w := by simpa [ι, ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] using
    HeightOneSpectrum.eq_adicCompletionExtension_of_continuous F L (w.below F) w (New.continuous_locMap (algebraMap F L) rfl) (fun z ↦ New.locMap_algebraMap _ _ z)
  have hv_incl : ∀ x : K_u, Valued.v (algebraMap K_u K_w x) = Valued.v x := by rw [← h_map]; exact unram_v_incl rfl hp hdeg hw_inert σ hσ_ord hw_fix
  have : TauCeti.IsUnramified K_u K_w := by
    rw [TauCeti.isUnramified_iff_normalizedValuation_algebraMap]; intro z; apply WithZero.coe_injective
    rw [← TauCeti.normalizedValuationWithZero_coe, ← TauCeti.normalizedValuationWithZero_coe, HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
      HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, Units.coe_map, MonoidHom.coe_ofClass, hv_incl z.val]
  let P : Polynomial K_u := Polynomial.X ^ 2 - Polynomial.C γ.val.trace * Polynomial.X + Polynomial.C γ.val.det
  have hP_sub : P = Polynomial.X ^ 2 - (Polynomial.C γ.val.trace * Polynomial.X - Polynomial.C γ.val.det) := by ring
  have hP_lt : (Polynomial.C γ.val.trace * Polynomial.X - Polynomial.C γ.val.det).degree < (Polynomial.X ^ 2 : Polynomial K_u).degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt ((Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num [Polynomial.degree_X_pow])) (Polynomial.degree_C_le.trans_lt (by norm_num [Polynomial.degree_X_pow])))
  have hP_monic : P.Monic := by rw [hP_sub]; exact (Polynomial.monic_X_pow 2).sub_of_left hP_lt
  have hP_deg : P.natDegree = 2 := by rw [← Polynomial.degree_eq_iff_natDegree_eq_of_pos (by norm_num), hP_sub, Polynomial.degree_sub_eq_left_of_degree_lt hP_lt]; norm_num [Polynomial.degree_X_pow]
  let P_w : Polynomial K_w := P.map (algebraMap K_u K_w); have hPw_monic : P_w.Monic := hP_monic.map _; have hPw_deg : P_w.natDegree = 2 := by rw [hP_monic.natDegree_map, hP_deg]
  have : Fact (Irreducible P) := ⟨Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hP_deg]) (fun μ h ↦ hellip μ (by simpa [P] using h))⟩
  have : Fact (Irreducible P_w) := ⟨Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hPw_deg]) (fun μ h ↦ hellip_w μ (by simpa [P_w, P, ← h_map] using h))⟩
  let E := AdjoinRoot P; let E_w := AdjoinRoot P_w
  have : Module.Finite K_u E := (AdjoinRoot.powerBasis' hP_monic).finite; have : Module.Finite K_w E_w := (AdjoinRoot.powerBasis' hPw_monic).finite; have : Module.Finite K_u E_w := Module.Finite.trans K_w E_w
  have hroot_w : P.eval₂ (algebraMap K_u E_w) (AdjoinRoot.root P_w) = 0 := by rw [IsScalarTower.algebraMap_eq K_u K_w E_w, ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root P_w
  let ι_E : E →ₐ[K_u] E_w := AdjoinRoot.liftAlgHom P (Algebra.ofId K_u E_w) (AdjoinRoot.root P_w) hroot_w
  let : Algebra E E_w := ι_E.toAlgebra; have : IsScalarTower K_u E E_w := IsScalarTower.of_algebraMap_eq fun x ↦ (ι_E.commutes x).symm
  let : ValuativeRel E := TauCeti.algebraicExtensionValuativeRel K_u E; let : TopologicalSpace E := TauCeti.algebraicExtensionNormedFieldTopology K_u E
  have : IsNonarchimedeanLocalField E := TauCeti.finiteExtension_isNonarchimedeanLocalField K_u E; have : ValuativeExtension K_u E := TauCeti.algebraicExtension_valuativeExtension K_u E
  let : ValuativeRel E_w := TauCeti.algebraicExtensionValuativeRel K_u E_w; let : TopologicalSpace E_w := TauCeti.algebraicExtensionNormedFieldTopology K_u E_w
  have : IsNonarchimedeanLocalField E_w := TauCeti.finiteExtension_isNonarchimedeanLocalField K_u E_w; have : ValuativeExtension K_u E_w := TauCeti.algebraicExtension_valuativeExtension K_u E_w
  have : ValuativeExtension E E_w := ValuativeExtension.of_isScalarTower (K := K_u); have : Module.Finite E E_w := Module.Finite.of_restrictScalars_finite K_u E E_w
  have h_adjoin_top : IntermediateField.adjoin E (Set.range (IsScalarTower.toAlgHom K_u K_w E_w)) = ⊤ := by
    rw [eq_top_iff]; intro x _; refine AdjoinRoot.induction_on P_w x fun q ↦ ?_; rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on' with
    | add f g ihf ihg => rw [map_add]; exact add_mem ihf ihg
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Algebra.smul_def]
      refine mul_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩) (pow_mem ?_ n)
      rw [show AdjoinRoot.root P_w = algebraMap E E_w (AdjoinRoot.root P) from (AdjoinRoot.liftAlgHom_root P (Algebra.ofId K_u E_w) (AdjoinRoot.root P_w) hroot_w).symm]
      exact IntermediateField.algebraMap_mem _ _
  have : TauCeti.IsUnramified E E_w := TauCeti.IsUnramified.of_adjoin_range_eq_top (F := E) (IsScalarTower.toAlgHom K_u K_w E_w) h_adjoin_top
  have : IsGalois E E_w := TauCeti.IsUnramified.isGalois E E_w
  have hroot_ne : AdjoinRoot.root P ≠ 0 := fun h0 ↦ by
    have hev := AdjoinRoot.eval₂_root P; rw [h0] at hev; have hdet0 : γ.val.det = 0 := by simpa [P] using hev
    simp [hdet0] at hdet
  let r₀ : Eˣ := Units.mk0 (AdjoinRoot.root P) hroot_ne
  have int_quad : ∀ {a b : K_u} {z : E}, Valued.v a ≤ 1 → Valued.v b ≤ 1 → z ^ 2 - AdjoinRoot.of P a * z + AdjoinRoot.of P b = 0 → z ∈ 𝒪[E] := fun {a b z} ha hb hz ↦ by
    have hv_le (c : K_u) (hc : Valued.v c ≤ 1) : ValuativeRel.valuation E (AdjoinRoot.of P c) ≤ 1 := by
      have hc' : c ∈ 𝒪[K_u] := by rw [HeightOneSpectrum.integer_eq_adicCompletionIntegers (w.below F), ValuationSubring.mem_toSubring, New.mem_LocInt]; exact hc
      rw [← AdjoinRoot.algebraMap_eq]; exact (ValuativeRel.isEquiv ((ValuativeRel.valuation E).comap (algebraMap K_u E)) (ValuativeRel.valuation K_u)).le_one_iff_le_one.2 ((Valuation.mem_integer_iff _ _).1 hc')
    by_contra hz_not; have hgt : 1 < ValuativeRel.valuation E z := by rwa [Valuation.mem_integer_iff, not_le] at hz_not
    have hle : ValuativeRel.valuation E (z ^ 2) ≤ ValuativeRel.valuation E z := by
      rw [show z ^ 2 = AdjoinRoot.of P a * z - AdjoinRoot.of P b by linear_combination hz]
      exact (Valuation.map_sub _ _ _).trans (max_le (by simpa using mul_le_mul_of_nonneg_right (hv_le a ha) zero_le) ((hv_le b hb).trans hgt.le))
    exact not_lt_of_ge hle (by simpa [pow_two] using mul_lt_mul_of_pos_right hgt (zero_le_one.trans_lt hgt))
  have hroot_eq : (AdjoinRoot.root P) ^ 2 - AdjoinRoot.of P γ.val.trace * AdjoinRoot.root P + AdjoinRoot.of P γ.val.det = 0 := by simpa [P] using AdjoinRoot.eval₂_root P
  have hr₀_mem : r₀.val ∈ 𝒪[E] := int_quad htr hdet.le hroot_eq
  have hr₀_inv_mem : r₀⁻¹.val ∈ 𝒪[E] := by
    refine int_quad (a := γ.val.trace / γ.val.det) (b := γ.val.det⁻¹) (z := r₀⁻¹.val) (by rw [div_eq_mul_inv, Valuation.map_mul, map_inv₀, hdet, inv_one, mul_one]; exact htr) (by rw [map_inv₀, hdet, inv_one]) ?_
    have hdet_ne : γ.val.det ≠ 0 := fun h ↦ by simp [h] at hdet
    have hof_ne : AdjoinRoot.of P γ.val.det ≠ 0 := fun h ↦ hdet_ne (AdjoinRoot.coe_injective' (f := P) (h.trans (map_zero _).symm))
    have h1 : AdjoinRoot.of P γ.val.det * (r₀.val) ^ 2 * ((r₀⁻¹.val) ^ 2 - AdjoinRoot.of P (γ.val.trace / γ.val.det) * r₀⁻¹.val + AdjoinRoot.of P (γ.val.det⁻¹)) =
        (r₀.val) ^ 2 - AdjoinRoot.of P γ.val.trace * r₀.val + AdjoinRoot.of P γ.val.det := by rw [show r₀⁻¹.val = (r₀.val)⁻¹ from rfl, map_div₀, map_inv₀]; field_simp [r₀.ne_zero, hof_ne]; ring
    exact (mul_eq_zero.mp (h1.trans hroot_eq)).resolve_left (mul_ne_zero hof_ne (pow_ne_zero 2 r₀.ne_zero))
  have hr₀_filt : r₀ ∈ TauCeti.unitFiltration E 0 := by rw [TauCeti.mem_unitFiltration_iff_exists]; exact ⟨⟨⟨r₀.val, hr₀_mem⟩, ⟨r₀⁻¹.val, hr₀_inv_mem⟩, Subtype.ext r₀.val_inv, Subtype.ext r₀.inv_val⟩, by simp, rfl⟩
  obtain ⟨β_E, _, hβ_norm⟩ := (Subgroup.ext_iff.mp (TauCeti.map_normUnits_unitFiltration E E_w 0) r₀).mpr hr₀_filt
  have hβ_norm_eq : algebraMap E E_w (Algebra.norm E (β_E : E_w)) = AdjoinRoot.root P_w := by
    have h1 := congrArg (fun u : Eˣ ↦ algebraMap E E_w u.val) hβ_norm; rw [TauCeti.Algebra.coe_normUnits] at h1
    exact h1.trans (AdjoinRoot.liftAlgHom_root P (Algebra.ofId K_u E_w) (AdjoinRoot.root P_w) hroot_w)
  have hσ_incl : σ_loc.comp (algebraMap K_u K_w) = algebraMap K_u K_w := by rw [← h_map]; exact unram_locMap_sigma_comp_incl rfl σ hw_fix
  have hPw_σ : P_w.eval₂ ((AdjoinRoot.of P_w).comp σ_loc) (AdjoinRoot.root P_w) = 0 := by rw [← Polynomial.eval₂_map, show P_w.map σ_loc = P_w by dsimp only [P_w]; rw [Polynomial.map_map, hσ_incl]]; exact AdjoinRoot.eval₂_root P_w
  let σ_E_ring : E_w →+* E_w := AdjoinRoot.lift ((AdjoinRoot.of P_w).comp σ_loc) (AdjoinRoot.root P_w) hPw_σ
  have hσE_fix : ∀ x : E, σ_E_ring (algebraMap E E_w x) = algebraMap E E_w x := fun x ↦ RingHom.congr_fun (by
    apply AdjoinRoot.ringHom_ext (f := σ_E_ring.comp ι_E.toRingHom) (g := ι_E.toRingHom)
    · apply RingHom.ext; intro z; change σ_E_ring (ι_E (AdjoinRoot.of P z)) = ι_E (AdjoinRoot.of P z)
      have hι : ι_E (AdjoinRoot.of P z) = AdjoinRoot.of P_w (algebraMap K_u K_w z) := by rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_eq K_u K_w E_w, AdjoinRoot.algebraMap_eq]; rfl
      rw [hι, show σ_E_ring (AdjoinRoot.of P_w (algebraMap K_u K_w z)) = AdjoinRoot.of P_w (σ_loc (algebraMap K_u K_w z)) from AdjoinRoot.lift_of _]
      exact congrArg (AdjoinRoot.of P_w) (RingHom.congr_fun hσ_incl z)
    · change σ_E_ring (ι_E (AdjoinRoot.root P)) = ι_E (AdjoinRoot.root P); rw [show ι_E (AdjoinRoot.root P) = AdjoinRoot.root P_w from AdjoinRoot.liftAlgHom_root _ _ _ _]; exact AdjoinRoot.lift_root _) x
  let σ_E_alg : E_w →ₐ[E] E_w := { σ_E_ring with commutes' := hσE_fix }
  have hσE_ring_pow : σ_E_ring ^ p = RingHom.id E_w := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext; intro x
      have hpow_of (n : ℕ) (z : K_w) : (σ_E_ring ^ n) (AdjoinRoot.of P_w z) = AdjoinRoot.of P_w ((σ_loc ^ n) z) := by
        induction n with | zero => rfl | succ n ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, pow_succ']; exact AdjoinRoot.lift_of _
      change (σ_E_ring ^ p) (AdjoinRoot.of P_w x) = AdjoinRoot.of P_w x; rw [hpow_of, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
    · have hpow_root (n : ℕ) : (σ_E_ring ^ n) (AdjoinRoot.root P_w) = AdjoinRoot.root P_w := by induction n with | zero => rfl | succ n ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; exact AdjoinRoot.lift_root _
      exact hpow_root p
  have hσE_alg_pow (n : ℕ) (y : E_w) : (σ_E_alg ^ n) y = (σ_E_ring ^ n) y := by induction n with | zero => rfl | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, pow_succ', RingHom.coe_mul, Function.comp_apply]; rfl
  let σ_E : E_w ≃ₐ[E] E_w := AlgEquiv.ofAlgHom σ_E_alg (σ_E_alg ^ (p - 1))
    (AlgHom.ext fun x ↦ by change (σ_E_alg * σ_E_alg ^ (p - 1)) x = x; rw [← pow_succ', Nat.sub_add_cancel hp.pos, hσE_alg_pow, hσE_ring_pow]; rfl)
    (AlgHom.ext fun x ↦ by change (σ_E_alg ^ (p - 1) * σ_E_alg) x = x; rw [← pow_succ, Nat.sub_add_cancel hp.pos, hσE_alg_pow, hσE_ring_pow]; rfl)
  have hσE_ne1 : σ_E ≠ 1 := fun h1 ↦ by
    obtain ⟨ω, _, hω_sub⟩ := unram_exists_unit_sigma_sub_eq_one rfl hp hdeg hw_inert σ hσ_ord hw_fix
    have hω_eq : σ_loc ω = ω := AdjoinRoot.coe_injective' (f := P_w) (by have h2 := congrArg (· (AdjoinRoot.of P_w ω)) h1; rwa [show σ_E (AdjoinRoot.of P_w ω) = AdjoinRoot.of P_w (σ_loc ω) from AdjoinRoot.lift_of _] at h2)
    rw [hω_eq, sub_self, map_zero] at hω_sub; exact zero_ne_one hω_sub
  have hσE_ord : orderOf σ_E = p := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (AlgEquiv.ext fun x ↦ by
    have hpow (n : ℕ) (y : E_w) : (σ_E ^ n) y = (σ_E_ring ^ n) y := by induction n with | zero => rfl | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; rfl
    rw [hpow, hσE_ring_pow]; rfl))).resolve_left (orderOf_eq_one_iff.not.mpr hσE_ne1)
  have hfin_KuKw : Module.finrank K_u K_w = p := by
    have hf : w.asIdeal.inertiaDeg (𝓞 F) = p := Nat.pow_right_injective (New.FinPlace.one_lt_q (w.below F)) (by simpa [New.FinPlace.q, hw_inert] using (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal)
    have hmul := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F); rw [hdeg, hf, ← mul_assoc] at hmul
    rw [HeightOneSpectrum.finrank_adicCompletion, (mul_eq_one.mp (mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm))).2, hf, one_mul]
  have hfin_EEw : Module.finrank E E_w = p := by
    have h1 := Module.finrank_mul_finrank K_u E E_w; have h2 := Module.finrank_mul_finrank K_u K_w E_w
    rw [(AdjoinRoot.powerBasis' hP_monic).finrank] at h1; rw [hfin_KuKw, (AdjoinRoot.powerBasis' hPw_monic).finrank] at h2
    change P.natDegree * Module.finrank E E_w = Module.finrank K_u E_w at h1; change p * P_w.natDegree = Module.finrank K_u E_w at h2; rw [hP_deg] at h1; rw [hPw_deg] at h2; omega
  have hprod_E : ∏ i ∈ Finset.range p, (σ_E ^ i) (β_E : E_w) = AdjoinRoot.root P_w := by
    have hcard : Fintype.card (E_w ≃ₐ[E] E_w) = p := by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfin_EEw]
    let e : Fin p ≃ (E_w ≃ₐ[E] E_w) := Equiv.ofBijective (fun i : Fin p ↦ σ_E ^ i.1) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (pow_injOn_Iio_orderOf (Nat.lt_of_lt_of_eq i.isLt hσE_ord.symm) (Nat.lt_of_lt_of_eq j.isLt hσE_ord.symm) hij), by simp [hcard]⟩)
    rw [← hβ_norm_eq, Algebra.norm_eq_prod_automorphisms]
    exact (Fin.prod_univ_eq_prod_range (fun i ↦ (σ_E ^ i) (β_E : E_w)) p).symm.trans (Fintype.prod_equiv e (fun i : Fin p ↦ (σ_E ^ i.1) (β_E : E_w)) (fun τ ↦ τ (β_E : E_w)) (fun _ ↦ rfl))
  let γ_w : GL (Fin 2) K_w := Matrix.GeneralLinearGroup.map ι γ
  have hγw_root : Polynomial.aeval γ_w.val P_w = 0 := by
    have hγ_ch : γ.val ^ 2 - γ.val.trace • γ.val + γ.val.det • (1 : Matrix (Fin 2) (Fin 2) K_u) = 0 := by
      have hch : ∀ {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R), M ^ 2 - M.trace • M + M.det • 1 = 0 := fun M ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
      exact hch γ.val
    have h0 : γ_w.val ^ 2 - ι γ.val.trace • γ_w.val + ι γ.val.det • 1 = 0 := by
      have hm := congrArg (Matrix.map · ι) hγ_ch
      have hpow : (γ.val ^ 2).map ι = γ_w.val ^ 2 := by rw [pow_two, pow_two]; exact Matrix.ext fun i j ↦ by simp only [γ_w, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
      have hsmul (c : K_u) (M : Matrix (Fin 2) (Fin 2) K_u) : (c • M).map ι = ι c • M.map ι := Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) K_u).map ι = 1 := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
      have hadd (A B : Matrix (Fin 2) (Fin 2) K_u) : (A + B).map ι = A.map ι + B.map ι := Matrix.ext fun i j ↦ map_add ι _ _
      have hsub (A B : Matrix (Fin 2) (Fin 2) K_u) : (A - B).map ι = A.map ι - B.map ι := Matrix.ext fun i j ↦ map_sub ι _ _
      rw [hadd, hsub, hpow, hsmul, hsmul, h1] at hm; simpa [γ_w] using hm
    simpa [P_w, P, ← h_map, Algebra.algebraMap_eq_smul_one] using h0
  let ρ : E_w →+* Matrix (Fin 2) (Fin 2) K_w := Ideal.Quotient.lift (Ideal.span {P_w}) (Polynomial.aeval γ_w.val).toRingHom fun q hq ↦ by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hq; rw [hy]; change (Polynomial.aeval γ_w.val) (P_w * y) = 0; rw [map_mul, hγw_root, zero_mul]
  have hρ_of (c : K_w) : ρ (AdjoinRoot.of P_w c) = Matrix.scalar (Fin 2) c := by
    change (Polynomial.aeval γ_w.val) (Polynomial.C c) = _; rw [Polynomial.aeval_C]; ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
  have hρ_root : ρ (AdjoinRoot.root P_w) = γ_w.val := (Ideal.Quotient.lift_mk _ _ _).trans (Polynomial.aeval_X _)
  let mapσMat : Matrix (Fin 2) (Fin 2) K_w →+* Matrix (Fin 2) (Fin 2) K_w :=
    { toFun := fun M ↦ Matrix.map M σ_loc, map_one' := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun A B ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two], map_zero' := Matrix.ext fun i j ↦ by simp, map_add' := fun A B ↦ Matrix.ext fun i j ↦ by simp }
  have hρ_σ : ∀ z : E_w, (ρ z).map σ_loc = ρ (σ_E z) := fun z ↦ RingHom.congr_fun (by
    apply AdjoinRoot.ringHom_ext (f := mapσMat.comp ρ) (g := ρ.comp σ_E.toRingHom)
    · apply RingHom.ext; intro c; change (ρ (AdjoinRoot.of P_w c)).map σ_loc = ρ (σ_E (AdjoinRoot.of P_w c))
      have h1 : σ_E (AdjoinRoot.of P_w c) = AdjoinRoot.of P_w (σ_loc c) := by change σ_E_ring (AdjoinRoot.of P_w c) = _; exact AdjoinRoot.lift_of hPw_σ
      rw [hρ_of, h1, hρ_of]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
    · change (ρ (AdjoinRoot.root P_w)).map σ_loc = ρ (σ_E (AdjoinRoot.root P_w))
      have h2 : σ_E (AdjoinRoot.root P_w) = AdjoinRoot.root P_w := by change σ_E_ring (AdjoinRoot.root P_w) = _; exact AdjoinRoot.lift_root hPw_σ
      rw [hρ_root, h2, hρ_root]; apply Matrix.ext; intro i j; simp only [γ_w, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply]
      exact RingHom.congr_fun (unram_locMap_sigma_comp_incl rfl σ hw_fix) (γ.val i j)) z
  let δ_w : GL (Fin 2) K_w := Units.map ρ.toMonoidHom β_E
  have hnorm_ind (n : ℕ) : (locTwistedNorm σ_loc n δ_w).val = ρ (∏ i ∈ Finset.range n, (σ_E ^ i) (β_E : E_w)) := by
    induction n with | zero => simp [locTwistedNorm, map_one] | succ n ih =>
      rw [locTwistedNorm, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply, ih, hρ_σ]; change ρ (β_E : E_w) * ρ (σ_E (∏ i ∈ Finset.range n, (σ_E ^ i) (β_E : E_w))) = _
      rw [← map_mul]; congr 1; rw [map_prod, Finset.prod_range_succ', show (σ_E ^ 0) (β_E : E_w) = β_E by simp, mul_comm (β_E : E_w)]
      exact congrArg (· * β_E.val) (Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; rfl)
  refine ⟨δ_w, 1, Units.ext ?_⟩; rw [inv_one, one_mul, mul_one, hnorm_ind p, hprod_E, hρ_root]

/-- Local twisted-norm existence at an inert unramified place for regular unit-determinant
integral-trace `γ ∈ GL₂(F_u)`. -/
theorem localEtaAux_inert_exists_norm_det_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (γ : GL (Fin 2) (New.LocField u))
    (hdet : Valued.v γ.val.det = 1) (htr : Valued.v γ.val.trace ≤ 1)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) :
    ∃ δ_w : GL (Fin 2) (New.LocField w),
      IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w γ := by
  by_cases hsplit_u : ∃ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det = 0
  · obtain ⟨μ₁, hμ₁⟩ := hsplit_u; set μ₂ := γ.val.trace - μ₁
    have hμ₂ : μ₂ ^ 2 - γ.val.trace * μ₂ + γ.val.det = 0 := by dsimp [μ₂]; linear_combination hμ₁
    have htr_eq : μ₁ + μ₂ = γ.val.trace := by dsimp [μ₂]; ring
    have hdet_eq : μ₁ * μ₂ = γ.val.det := by dsimp [μ₂]; linear_combination -hμ₁
    have hdet_ne : γ.val.det ≠ 0 := fun h ↦ by simp [h] at hdet
    have hle1 : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det = 0 → Valued.v μ ≤ 1 := fun μ hμ ↦ by
      by_contra! hgt
      have h1 : Valued.v (-(γ.val.trace * μ) + γ.val.det) < Valued.v (μ ^ 2) := (Valuation.map_add _ _ _).trans_lt (max_lt
        (by rw [Valuation.map_neg, Valuation.map_mul, map_pow, sq]; exact (mul_le_of_le_one_left' htr).trans_lt (by simpa using mul_lt_mul_of_pos_right hgt (zero_lt_one.trans hgt)))
        (by rw [hdet, map_pow]; exact one_lt_pow₀ hgt two_ne_zero))
      have h3 : Valued.v (μ ^ 2 - γ.val.trace * μ + γ.val.det) = Valued.v (μ ^ 2) := by rw [sub_eq_add_neg, add_assoc]; exact Valuation.map_add_eq_of_lt_left Valued.v h1
      rw [hμ, map_zero] at h3; exact absurd h3.symm (lt_trans zero_lt_one (by rw [map_pow]; exact one_lt_pow₀ hgt two_ne_zero)).ne'
    have hprod_v : Valued.v μ₁ * Valued.v μ₂ = 1 := by rw [← Valuation.map_mul, hdet_eq, hdet]
    obtain ⟨h, hh⟩ := exists_conj_diagGL_fin_two γ (Units.mk0 μ₁ (left_ne_zero_of_mul (hdet_eq.symm ▸ hdet_ne)))
      (Units.mk0 μ₂ (right_ne_zero_of_mul (hdet_eq.symm ▸ hdet_ne))) (fun heq ↦ hreg <| by rw [← htr_eq, ← hdet_eq, (by simpa using congrArg Units.val heq : μ₁ = μ₂)]; ring) htr_eq hdet_eq
    obtain ⟨β₁, _, hβ₁⟩ := unram_localNormAt_surj_units hw hp hdeg hw_inert σ hσ_ord hw_fix (a := Units.mk0 μ₁ _)
      ((hle1 μ₁ hμ₁).eq_or_lt.resolve_right fun hlt ↦ (mul_lt_one_of_lt_of_le hlt (hle1 μ₂ hμ₂)).ne hprod_v)
    obtain ⟨β₂, _, hβ₂⟩ := unram_localNormAt_surj_units hw hp hdeg hw_inert σ hσ_ord hw_fix (a := Units.mk0 μ₂ _)
      ((hle1 μ₂ hμ₂).eq_or_lt.resolve_right fun hlt ↦ (mul_lt_one_of_lt_of_le hlt (hle1 μ₁ hμ₁)).ne (mul_comm (Valued.v μ₁) (Valued.v μ₂) ▸ hprod_v))
    refine ⟨TauCeti.diagGL ![β₁, β₂], (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h)⁻¹, ?_⟩
    rw [locTwistedNorm_diagGL hw hp hdeg σ hσ_ord hw_fix β₁ β₂, hβ₁, hβ₂, ← hh, map_mul, map_mul, map_inv, inv_inv]; group
  · push Not at hsplit_u
    by_cases hsplit_w : ∃ μ : New.LocField w, μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ + New.locMap (algebraMap F L) hw γ.val.det = 0
    · obtain ⟨M, a, d, _, hM_tr, hM_det, ha, hγ_eq, hmax⟩ := elliptic_exists_maximal_order_gen γ hdet hreg hsplit_u
      obtain ⟨hp2, μ, hμ_tr, hμ_det, hμ_v, hμ_diff⟩ := elliptic_split_forces_two_and_root hw hp hdeg hw_inert σ hσ_ord hw_fix γ hsplit_u hsplit_w M a d hM_tr hM_det hγ_eq hmax
      subst hp2; obtain ⟨δ₀, _, _, _, _, hN₀, _⟩ := elliptic_split_exists_norm_lift hw hdeg hw_inert σ hσ_ord hw_fix γ hdet M a d hM_tr hM_det ha hγ_eq μ hμ_tr hμ_det hμ_v hμ_diff
      exact ⟨δ₀, 1, by simpa using hN₀⟩
    · push Not at hsplit_w; exact inert_norm_det_one_elliptic_inert hw hp hdeg hw_inert σ hσ_ord hw_fix γ hdet htr hsplit_u hsplit_w

private lemma scalar_inv_mul_det_eq {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g).val.det = (z⁻¹.val) ^ 2 * g.val.det := by
  change (Matrix.GeneralLinearGroup.det ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g)).val = _
  rw [map_mul, map_inv, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]; rfl

private lemma scalar_inv_mul_trace_eq {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g).val.trace = z⁻¹.val * g.val.trace := by
  rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)), Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
    show Matrix.scalar (Fin 2) z⁻¹.val = z⁻¹.val • (1 : Matrix (Fin 2) (Fin 2) R) from Matrix.ext fun i j ↦ by simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply],
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Inert-place `η`-twist extraction and `2 p ∣ v(det) ∧ IsLocalNormAt` criterion at
`locMaxCompact u`, normalizing `z_u = 1` when `v(det γ_u) = 1`. -/
theorem localEtaAux_inert_place {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (hnorm_iff : ∀ t : (New.LocField u)ˣ,
      t ∈ (localNormAt hw).range ↔ (p : ℤ) ∣ (Valued.v t.val).log)
    (ω_u η_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ t : (New.LocField u)ˣ, Valued.v t.val = 1 → ω_u t = 1)
    (hη_norm : ∀ t : (New.LocField u)ˣ, η_u t = 1 ↔ t ∈ (localNormAt hw).range)
    (γ_u : GL (Fin 2) (New.LocField u)) (hreg : γ_u.val.trace ^ 2 ≠ 4 * γ_u.val.det)
    (hO_ne : ∃ i : Fin p,
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (locMaxCompact u)
        (localDoubleCosetTestFn (ω_u * η_u ^ i.1) (locMaxCompact u) 1) γ_u ≠ 0) :
    ∃ z_u : (New.LocField u)ˣ,
      (Valued.v γ_u.val.det = 1 → z_u = 1) ∧
      (∀ i : Fin p,
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (locMaxCompact u)
          (localDoubleCosetTestFn (ω_u * η_u ^ i.1) (locMaxCompact u) 1) γ_u =
        ((η_u z_u : ℂˣ) : ℂ)⁻¹ ^ i.1 *
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (locMaxCompact u)
            (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ_u) ∧
      ∀ a : (New.LocField u)ˣ,
        let γ_a := Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ_u
        a * z_u ∈ (localNormAt hw).range ↔
          (2 * (p : ℤ)) ∣ (Valued.v γ_a.val.det).log ∧
          ∃ δ_w : GL (Fin 2) (New.LocField w),
            IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w γ_a := by
  obtain ⟨i₀, hi₀⟩ := hO_ne
  obtain ⟨q₀, hq₀⟩ : ∃ q : DoubleCoset.Quotient (locCentralizer γ_u : Set _) ((locCenter u ⊔ locMaxCompact u : Subgroup _) : Set _),
      localDoubleCosetTestFn (ω_u * η_u ^ i₀.1) (locMaxCompact u) 1 (q.out⁻¹ * γ_u * q.out) ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hi₀ <| finsum_eq_zero_of_forall_eq_zero fun q ↦ by rw [hnone q, mul_zero]
  obtain ⟨z₀, hz₀⟩ := (locCenter_sup_maxCompact_mem_iff _).mp (show q₀.out⁻¹ * γ_u * q₀.out ∈ locCenter u ⊔ locMaxCompact u by by_contra hnot; exact hq₀ (unram_testFn_unit_eq_zero _ hnot))
  have hz_det_of : ∀ {z : (New.LocField u)ˣ} {q : DoubleCoset.Quotient (locCentralizer γ_u : Set _) ((locCenter u ⊔ locMaxCompact u : Subgroup _) : Set _)},
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (q.out⁻¹ * γ_u * q.out) ∈ locMaxCompact u → Valued.v z.val ^ 2 = Valued.v γ_u.val.det := fun {z q} hmem ↦ by
    have hd := ((locMaxCompact_mem_iff _).mp hmem).2; rw [scalar_inv_mul_det_eq, testFnAux_det_conj_eq, Valuation.map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, inv_pow] at hd; exact eq_of_inv_mul_eq_one hd
  have hz₀_det : Valued.v z₀.val ^ 2 = Valued.v γ_u.val.det := hz_det_of hz₀
  have hz₀_tr : Valued.v (z₀⁻¹.val * γ_u.val.trace) ≤ 1 := by
    have hent := ((locMaxCompact_mem_iff _).mp hz₀).1; rw [← testFnAux_trace_conj_eq q₀.out γ_u, ← scalar_inv_mul_trace_eq, Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hent 0 0) (hent 1 1))
  let z_u : (New.LocField u)ˣ := (New.uniformizer u) ^ (-((Valued.v γ_u.val.det).log / 2))
  have hlog2 (t : (New.LocField u)ˣ) : (Valued.v t.val ^ 2).log = 2 * (Valued.v t.val).log := by have h0 := Valued.v.ne_zero_iff.mpr t.ne_zero; rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp]; norm_num
  have hzu_v : Valued.v z_u.val = Valued.v z₀.val := by
    have h0 := Valued.v.ne_zero_iff.mpr z₀.ne_zero; dsimp [z_u]; rw [Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
    simp [← hz₀_det, hlog2 z₀, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0), WithZero.exp_log h0]
  have hzu_det : Valued.v z_u.val ^ 2 = Valued.v γ_u.val.det := by rw [hzu_v, hz₀_det]
  have hη_unram : ∀ t : (New.LocField u)ˣ, Valued.v t.val = 1 → η_u t = 1 := fun t ht ↦ (hη_norm t).mpr ((hnorm_iff t).mpr (by rw [ht, WithZero.log_one]; exact dvd_zero _))
  refine ⟨z_u, fun h1 ↦ by simp [z_u, h1], fun i ↦ ?_, fun a ↦ ?_⟩
  · have hωi_unram : ∀ t : (New.LocField u)ˣ, Valued.v t.val = 1 → (ω_u * η_u ^ i.1) t = 1 := fun t ht ↦ by simp [hω_unram t ht, hη_unram t ht]
    have hterm : ∀ q : DoubleCoset.Quotient (locCentralizer γ_u : Set _) ((locCenter u ⊔ locMaxCompact u : Subgroup _) : Set _),
        localDoubleCosetTestFn (ω_u * η_u ^ i.1) (locMaxCompact u) 1 (q.out⁻¹ * γ_u * q.out) =
        ((η_u z_u : ℂˣ) : ℂ)⁻¹ ^ i.1 * localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (q.out⁻¹ * γ_u * q.out) := fun q ↦ by
      by_cases hmem : q.out⁻¹ * γ_u * q.out ∈ locCenter u ⊔ locMaxCompact u
      · obtain ⟨z_q, hz_q⟩ := (locCenter_sup_maxCompact_mem_iff _).mp hmem
        have hzq_v : Valued.v z_q.val = Valued.v z_u.val := by
          have hl : (Valued.v z_q.val).log = (Valued.v z_u.val).log := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by rw [← hlog2 z_q, ← hlog2 z_u, (hz_det_of hz_q).trans hzu_det.symm])
          rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr z_q.ne_zero), ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr z_u.ne_zero), hl]
        have hratio_v : Valued.v (z_q * z_u⁻¹).val = 1 := by rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀, hzq_v]; exact mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr z_u.ne_zero)
        have hη_eq : η_u z_q = η_u z_u := by have h1 := hη_unram _ hratio_v; rwa [map_mul, map_inv, mul_inv_eq_one] at h1
        rw [unram_testFn_unit_eq (ω_u * η_u ^ i.1) hωi_unram hz_q, unram_testFn_unit_eq ω_u hω_unram hz_q]
        simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, hη_eq, mul_inv, inv_pow]; ring
      · rw [unram_testFn_unit_eq_zero _ hmem, unram_testFn_unit_eq_zero _ hmem, mul_zero]
    dsimp only [localOrbitalSum]; symm; rw [← smul_eq_mul, smul_finsum]; refine finsum_congr fun q ↦ ?_; rw [hterm q, smul_eq_mul]; ring
  · intro γ_a
    have hγa_det : Valued.v γ_a.val.det = Valued.v (a * z_u).val ^ 2 := by
      have h1 : γ_a.val.det = a.val ^ 2 * γ_u.val.det := by simp [γ_a, Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.det_fin_two, sq]
      rw [h1, Valuation.map_mul, map_pow, ← hzu_det, Units.val_mul, Valuation.map_mul, mul_pow]
    have hdvd_iff : (2 * (p : ℤ)) ∣ (Valued.v γ_a.val.det).log ↔ a * z_u ∈ (localNormAt hw).range := by rw [hγa_det, hlog2 (a * z_u), mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0), ← hnorm_iff]
    refine ⟨fun ha_mem ↦ ⟨hdvd_iff.mpr ha_mem, ?_⟩, fun ⟨hdvd, _⟩ ↦ hdvd_iff.mp hdvd⟩
    let γ' : GL (Fin 2) (New.LocField u) := (Matrix.GeneralLinearGroup.scalar (Fin 2) z_u)⁻¹ * γ_u
    have hγ'_det : Valued.v γ'.val.det = 1 := by dsimp only [γ']; rw [scalar_inv_mul_det_eq, Valuation.map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, ← hzu_det, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (Valued.v.ne_zero_iff.mpr z_u.ne_zero))]
    have hγ'_tr : Valued.v γ'.val.trace ≤ 1 := by dsimp only [γ']; rw [scalar_inv_mul_trace_eq, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hzu_v, ← map_inv₀, ← Units.val_inv_eq_inv_val, ← Valuation.map_mul]; exact hz₀_tr
    have hγ'_reg : γ'.val.trace ^ 2 ≠ 4 * γ'.val.det := fun heq ↦ by dsimp only [γ'] at heq; rw [scalar_inv_mul_trace_eq, scalar_inv_mul_det_eq, mul_pow] at heq; exact hreg (mul_left_cancel₀ (pow_ne_zero 2 z_u⁻¹.ne_zero) (by linear_combination heq))
    obtain ⟨δ', h, hh⟩ := localEtaAux_inert_exists_norm_det_one hw hp hdeg hw_inert σ hσ_ord hw_fix γ' hγ'_det hγ'_tr hγ'_reg
    obtain ⟨α, hα⟩ := ha_mem; refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) α * δ', h, ?_⟩; rw [testFnAux_locTwistedNorm_scalar_mul]
    have hsc_norm : (∏ i ∈ Finset.range p, Units.map ((New.locMap σ.toRingHom hw_fix) ^ i).toMonoidHom α) = Units.map (New.locMap (algebraMap F L) hw).toMonoidHom (a * z_u) := Units.ext <| by
      rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← hα, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix α]; simp [Units.coe_map]
    have hmap_sc (s : (New.LocField u)ˣ) : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (Matrix.GeneralLinearGroup.scalar (Fin 2) s) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom s) := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar]
    rw [hsc_norm, mul_assoc h⁻¹, ← mul_assoc _ _ h, ← mul_assoc h⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom (a * z_u)) h⁻¹,
      mul_assoc _ h⁻¹ _, mul_assoc, hh, ← hmap_sc, ← map_mul, show Matrix.GeneralLinearGroup.scalar (Fin 2) (a * z_u) * γ' = γ_a by dsimp [γ', γ_a]; rw [map_mul, mul_assoc]; simp]

end LocalEtaAux
end Lib.HilbertGalois.BaseChange
