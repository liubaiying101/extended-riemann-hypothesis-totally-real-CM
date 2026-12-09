module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Nagata

/-!
# Auxiliary Krull Dimension & Pullback Lemmas for `RMMinCompactCodimTwo`

General scheme-theoretic Krull dimension inequalities (integral morphisms, surjective closed maps,
holomorphic derivations into `ℂ`, and pullbacks along open immersions and integral morphisms)
factored out of `RMMinCompactCodimTwo` to stay under the 400 LOC limit.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped nonZeroDivisors Topology TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

lemma eq_of_specializes_of_isIntegralHom {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] {x y : X} (hxy : x ⤳ y) (hf : f y = f x) : y = x := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (Set.mem_univ (f y))
  have hxU : f x ∈ U := hf ▸ hyU
  let x' : (f ⁻¹ᵁ U).toScheme := ⟨x, hxU⟩; let y' : (f ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
  have hxy' : x' ⤳ y' := ((f ⁻¹ᵁ U).ι.isOpenEmbedding.isInducing.specializes_iff).mp hxy
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let px : PrimeSpectrum Γ(X, f ⁻¹ᵁ U) := hV.isoSpec.hom x'
  let py : PrimeSpectrum Γ(X, f ⁻¹ᵁ U) := hV.isoSpec.hom y'
  have hpxy : px ≤ py :=
    (PrimeSpectrum.le_iff_specializes px py).mpr (hxy'.map hV.isoSpec.hom.continuous)
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have _ : Algebra.IsIntegral Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := ⟨f.isIntegral_app U hU⟩
  have hcom : PrimeSpectrum.comap (f.app U).hom py = PrimeSpectrum.comap (f.app U).hom px := by
    have hcomp : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
      rw [Scheme.Hom.app_eq_appLE]; exact hU.SpecMap_appLE_fromSpec f hV le_rfl
    have hpy_from : hV.fromSpec py = y := by
      change (hV.isoSpec.hom ≫ hV.fromSpec) y' = y; rw [IsAffineOpen.isoSpec_hom_fromSpec]; rfl
    have hpx_from : hV.fromSpec px = x := by
      change (hV.isoSpec.hom ≫ hV.fromSpec) x' = x; rw [IsAffineOpen.isoSpec_hom_fromSpec]; rfl
    exact hU.fromSpec.isOpenEmbedding.injective (by
      change (Spec.map (f.app U) ≫ hU.fromSpec) py = (Spec.map (f.app U) ≫ hU.fromSpec) px
      rw [hcomp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpy_from, hpx_from, hf])
  have hp_eq : px = py := by
    by_contra hne
    have hlt : px.asIdeal < py.asIdeal := lt_of_le_of_ne hpxy (fun h ↦ hne (PrimeSpectrum.ext h))
    have _ : px.asIdeal.IsPrime := px.isPrime
    exact (Ideal.IsIntegral.under_lt_under (R := Γ(Y, U)) hlt).ne (congrArg PrimeSpectrum.asIdeal hcom).symm
  exact (congrArg Subtype.val (hV.isoSpec.hom.isOpenEmbedding.injective hp_eq)).symm

lemma topologicalKrullDim_le_of_isIntegralHom {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have hcl : IsClosedMap f := f.isClosedMap
  refine Order.krullDim_le_of_strictMono
    (fun Z ↦ ⟨f '' Z, Z.isIrreducible.image f f.continuous.continuousOn, hcl _ Z.isClosed⟩)
    fun Z₁ Z₂ hlt ↦ lt_of_le_of_ne (Set.image_mono hlt.le) fun heq ↦ hlt.ne ?_
  obtain ⟨z₁, hz₁⟩ := QuasiSober.sober Z₁.isIrreducible Z₁.isClosed
  obtain ⟨z₂, hz₂⟩ := QuasiSober.sober Z₂.isIrreducible Z₂.isClosed
  have hz₁' : closure {z₁} = (Z₁ : Set X) := hz₁
  have hz₂' : closure {z₂} = (Z₂ : Set X) := hz₂
  have hsp : z₂ ⤳ z₁ := specializes_iff_mem_closure.mpr
    (by rw [hz₂']; exact hlt.le (SetLike.mem_coe.mp (show z₁ ∈ (Z₁ : Set X) by rw [← hz₁']; exact subset_closure rfl)))
  have hf_img : f '' (Z₁ : Set X) = closure {f z₁} := by
    refine le_antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
      ⟨z₁, SetLike.mem_coe.mp (show z₁ ∈ (Z₁ : Set X) by rw [← hz₁']; exact subset_closure rfl), rfl⟩)
      (hcl _ Z₁.isClosed))
    rintro _ ⟨w, hw, rfl⟩
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr (by rw [hz₁']; exact hw)).map f.continuous)
  have hfz₂_mem : f z₂ ∈ closure ({f z₁} : Set Y) := by
    rw [← hf_img, show f '' (Z₁ : Set X) = f '' (Z₂ : Set X) from congrArg SetLike.coe heq]
    exact ⟨z₂, SetLike.mem_coe.mp (show z₂ ∈ (Z₂ : Set X) by rw [← hz₂']; exact subset_closure rfl), rfl⟩
  have hfz : f z₁ = f z₂ := ((specializes_iff_mem_closure.mpr hfz₂_mem).antisymm (hsp.map f.continuous)).eq
  exact TopologicalSpace.IrreducibleCloseds.ext (by rw [← hz₁', eq_of_specializes_of_isIntegralHom f hsp hfz, hz₂'])

lemma topologicalKrullDim_le_of_isClosedMap_of_surjective {X Y : Scheme.{0}}
    (f : X ⟶ Y) (hcl : IsClosedMap f) (hsurj : Function.Surjective f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  by_cases hY : IsEmpty Y
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds Y) :=
      ⟨fun Z ↦ by obtain ⟨y, _⟩ := Z.isIrreducible.nonempty; exact hY.false y⟩
    have hbot : topologicalKrullDim Y = ⊥ := Order.krullDim_eq_bot
    exact hbot ▸ bot_le
  obtain ⟨y₀⟩ := not_isEmpty_iff.mp hY; obtain ⟨x₀, _⟩ := hsurj y₀
  have _ : Nonempty (TopologicalSpace.IrreducibleCloseds Y) := ⟨⟨closure {y₀}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have _ : Nonempty (TopologicalSpace.IrreducibleCloseds X) := ⟨⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  rw [topologicalKrullDim, topologicalKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun l ↦ ?_)
  have hlift (l : LTSeries (TopologicalSpace.IrreducibleCloseds Y)) :
      ∃ L : LTSeries (TopologicalSpace.IrreducibleCloseds X),
        L.length = l.length ∧ ∃ x : X, L.head.carrier = closure {x} ∧ IsGenericPoint (f x) l.head := by
    induction l using RelSeries.inductionOn with
    | singleton Z =>
      obtain ⟨y, hy⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed; obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨RelSeries.singleton _ ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩, rfl, x, rfl, hy⟩
    | cons l Z hlt ih =>
      obtain ⟨L, hlen, x₁, hx₁_eq, hx₁_gen⟩ := ih
      obtain ⟨y₀, hy₀⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
      have hy₀' : closure {y₀} = (Z : Set Y) := hy₀; have hlt' : Z < l.head := hlt
      have hx₁_gen' : closure {f x₁} = (l.head : Set Y) := hx₁_gen
      have hsp_y : f x₁ ⤳ y₀ := specializes_iff_mem_closure.mpr (by
        rw [hx₁_gen']; exact hlt'.le (SetLike.mem_coe.mp (show y₀ ∈ (Z : Set Y) by rw [← hy₀']; exact subset_closure rfl)))
      obtain ⟨x₀, hx₀_sp, hfx₀⟩ := hcl.specializingMap hsp_y
      have hne_x : x₀ ≠ x₁ := fun h ↦ by
        subst h; exact hlt'.ne (TopologicalSpace.IrreducibleCloseds.ext (by rw [← hy₀', ← hfx₀, hx₁_gen']))
      have hlt_x : (⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          TopologicalSpace.IrreducibleCloseds X) < L.head := by
        refine lt_of_le_of_ne (by
          change closure {x₀} ⊆ L.head.carrier; rw [hx₁_eq]
          exact closure_minimal (Set.singleton_subset_iff.mpr
            (specializes_iff_mem_closure.mp hx₀_sp)) isClosed_closure) ?_
        intro heq
        have hx₀_in : x₁ ∈ closure ({x₀} : Set X) := by
          have := congrArg SetLike.coe heq; change closure {x₀} = L.head.carrier at this
          rw [hx₁_eq] at this; exact this ▸ subset_closure rfl
        exact hne_x ((specializes_iff_mem_closure.mpr hx₀_in).antisymm hx₀_sp).eq
      exact ⟨L.cons _ hlt_x, by simp [hlen], x₀, rfl, by simpa [hfx₀] using hy₀⟩
  obtain ⟨L, hL, -⟩ := hlift l
  exact le_iSup_of_le L (by simp [hL])

lemma ringKrullDim_ge_of_isIntegral_inj {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {s : ℕ} (ψ : MvPolynomial (Fin s) K →ₐ[K] A)
    (hinj : Function.Injective ψ) (hint : ψ.IsIntegral) : (s : WithBot ℕ∞) ≤ ringKrullDim A := by
  let R₀ := MvPolynomial (Fin s) K
  let _ : Algebra R₀ A := ψ.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral R₀ A := ⟨hint⟩
  have _ : FaithfulSMul R₀ A := (faithfulSMul_iff_algebraMap_injective R₀ A).mpr hinj
  have hle : ringKrullDim R₀ ≤ ringKrullDim A := by
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l ↦ ?_)
    have hbot : Ideal.under R₀ (⊥ : Ideal A) ≤ l.head.asIdeal := by
      change Ideal.comap ψ.toRingHom ⊥ ≤ l.head.asIdeal
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot ψ.toRingHom).mp hinj]
      exact bot_le
    obtain ⟨P, -, hP, hPlies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ hbot
    have _ : P.IsPrime := hP; have _ : P.LiesOver l.head.asIdeal := ⟨hPlies.symm⟩
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by simp [hL])
  have hR₀ : ringKrullDim R₀ = (s : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  exact hR₀ ▸ hle

lemma finrank_le_ringKrullDim_of_deriv {g : ℕ} {O B : Type} [CommRing O] [IsDomain O]
    [CommRing B] [IsDomain B] [Algebra O B] (hOB : Function.Injective (algebraMap O B))
    [Algebra.FiniteType O B] (ev₀ : B →+* ℂ) (hev₀ : Function.Injective ev₀)
    (δ : (Fin g → ℂ) → B → ℂ)
    (h_lin : ∀ (c : ℂ) (v w : Fin g → ℂ) (b : B), δ (c • v + w) b = c * δ v b + δ w b)
    (h_add : ∀ v a b, δ v (a + b) = δ v a + δ v b)
    (h_mul : ∀ v a b, δ v (a * b) = ev₀ a * δ v b + ev₀ b * δ v a)
    (h_base : ∀ v (o : O), δ v (algebraMap O B o) = 0)
    (h_inj : ∀ v, (∀ b : B, δ v b = 0) → v = 0) :
    (g : WithBot ℕ∞) ≤ ringKrullDim (B ⊗[O] Localization (nonZeroDivisors O)) := by
  classical
  let K := Localization (nonZeroDivisors O); let A := B ⊗[O] K
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors O)
  let e_loc : A ≃ₐ[B] Localization M := Localization.tensorLeftAlgEquiv (nonZeroDivisors O) B
  have hM_le : M ≤ nonZeroDivisors B := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero ho (hOB (h0.trans (map_zero _).symm))
  let _ : IsDomain (Localization M) := IsLocalization.isDomain_localization hM_le
  let _ : Algebra K A := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let _ : Algebra K (Localization M) := (e_loc.toRingHom.comp (algebraMap K A)).toAlgebra
  let e_locK : K ⊗[O] B ≃ₐ[K] Localization M :=
    { (Algebra.TensorProduct.comm O K B).toRingEquiv.trans e_loc.toRingEquiv with commutes' := fun _ ↦ rfl }
  have _ : Algebra.FiniteType K (Localization M) :=
    Algebra.FiniteType.of_surjective e_locK.toAlgHom e_locK.surjective
  obtain ⟨s, ψ, hψ_inj, hψ_int⟩ := exists_integral_inj_algHom_of_fg K (Localization M)
  have hs_le : (s : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [ringKrullDim_eq_of_ringEquiv e_loc.toRingEquiv]
    exact ringKrullDim_ge_of_isIntegral_inj ψ hψ_inj hψ_int
  let L := FractionRing B
  let φML : Localization M →+* L :=
    IsLocalization.lift (M := M) (g := algebraMap B L) fun ⟨_, o, ho, rfl⟩ ↦
      IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero ho
        (hOB (by simpa using (map_eq_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mp h0))
  let _ : Algebra (Localization M) L := φML.toAlgebra
  have _ : IsScalarTower B (Localization M) L := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  have _ : IsFractionRing (Localization M) L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M (Localization M) L
  let _ : Algebra K L := ((algebraMap (Localization M) L).comp (algebraMap K (Localization M))).toAlgebra
  have _ : IsScalarTower K (Localization M) L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : CharZero O := ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) (by simpa using congrArg (ev₀.comp (algebraMap O B)) h)⟩
  have _ : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (R := O) (IsFractionRing.injective O K (by simpa using h))⟩
  let evL : L →+* ℂ := IsFractionRing.lift hev₀
  have hevL_inj : Function.Injective evL := evL.injective
  have hevL_B (b : B) : evL (algebraMap B L b) = ev₀ b := IsFractionRing.lift_algebraMap hev₀ b
  have h_nz (u : B⁰) : ev₀ u.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero u.2 (hev₀ (h0.trans (map_zero _).symm))
  have hδ_one (v : Fin g → ℂ) : δ v 1 = 0 := by
    have h1 := h_mul v 1 1; rw [mul_one, map_one, one_mul] at h1
    exact add_left_cancel (a := δ v 1) (by simpa using h1.symm)
  let dL (v : Fin g → ℂ) (x : L) : ℂ :=
    Localization.liftOn x (fun a (b : B⁰) ↦ (ev₀ b.1 * δ v a - ev₀ a * δ v b.1) / (ev₀ b.1) ^ 2)
      fun {a a' b b'} h ↦ by
        obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
        have hab : b'.1 * a = b.1 * a' := mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) hc
        have hderiv := congrArg (δ v) hab; rw [h_mul, h_mul] at hderiv
        have hev_ab : ev₀ b'.1 * ev₀ a = ev₀ b.1 * ev₀ a' := by rw [← map_mul, ← map_mul, hab]
        field_simp [h_nz b, h_nz b']
        linear_combination (ev₀ b.1) * (ev₀ b'.1) * hderiv - (ev₀ b.1 * δ v b'.1 + ev₀ b'.1 * δ v b.1) * hev_ab
  have hdL_mk (v : Fin g → ℂ) (a : B) (b : B⁰) :
      dL v (Localization.mk a b) = (ev₀ b.1 * δ v a - ev₀ a * δ v b.1) / (ev₀ b.1) ^ 2 := rfl
  have hdL_B (v : Fin g → ℂ) (a : B) : dL v (algebraMap B L a) = δ v a := by
    change dL v (Localization.mk a 1) = δ v a
    rw [hdL_mk, OneMemClass.coe_one, map_one, hδ_one, mul_zero, sub_zero, one_pow, div_one, one_mul]
  have hdL_lin (c : ℂ) (v w : Fin g → ℂ) (x : L) : dL (c • v + w) x = c * dL v x + dL w x := by
    induction x using Localization.induction_on with
    | H ab => rcases ab with ⟨a, b⟩; simp only [hdL_mk, h_lin]; ring
  have hdL_add (v : Fin g → ℂ) (x y : L) : dL v (x + y) = dL v x + dL v y := by
    induction x, y using Localization.induction_on₂ with
    | H ab cd =>
      rcases ab with ⟨a, b⟩; rcases cd with ⟨c, d⟩; rw [Localization.add_mk, hdL_mk, hdL_mk, hdL_mk]
      simp only [Submonoid.coe_mul, map_mul, map_add, h_add, h_mul]; field_simp [h_nz b, h_nz d]; ring
  have hdL_mul (v : Fin g → ℂ) (x y : L) : dL v (x * y) = evL x * dL v y + evL y * dL v x := by
    induction x, y using Localization.induction_on₂ with
    | H ab cd =>
      rcases ab with ⟨a, b⟩; rcases cd with ⟨c, d⟩; rw [Localization.mk_mul, hdL_mk, hdL_mk, hdL_mk]
      have hev_mk (r : B) (s : B⁰) : evL (Localization.mk r s) = ev₀ r / ev₀ s.1 := by
        refine (eq_div_iff (h_nz s)).mpr ?_
        rw [← hevL_B s.1, ← hevL_B r, ← map_mul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one]
        congr 1; exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))
      rw [hev_mk a b, hev_mk c d]; simp only [Submonoid.coe_mul, map_mul, h_mul]; field_simp [h_nz b, h_nz d]; ring
  have hdL_zero (v : Fin g → ℂ) : dL v 0 = 0 := by
    have h0 := hdL_add v 0 0; rw [zero_add] at h0; exact add_left_cancel (a := dL v 0) (by simpa using h0.symm)
  have hdL_neg (v : Fin g → ℂ) (x : L) : dL v (-x) = -dL v x := by
    have h0 := hdL_add v x (-x); rw [add_neg_cancel, hdL_zero] at h0; exact eq_neg_of_add_eq_zero_right h0.symm
  have hdL_inv (v : Fin g → ℂ) (x : L) : dL v x⁻¹ = -dL v x / (evL x) ^ 2 := by
    by_cases hx : x = 0; · simp [hx, hdL_zero]
    have h1 := hdL_mul v x x⁻¹; rw [mul_inv_cancel₀ hx, (map_one (algebraMap B L)).symm, hdL_B, hδ_one, map_inv₀] at h1
    have hevx : evL x ≠ 0 := fun h0 ↦ hx (hevL_inj (by simpa using h0))
    calc dL v x⁻¹ = (evL x * dL v x⁻¹ + (evL x)⁻¹ * dL v x - (evL x)⁻¹ * dL v x) / evL x := by field_simp [hevx]; ring
      _ = -dL v x / (evL x) ^ 2 := by rw [← h1]; field_simp [hevx]; ring
  have hdL_K (v : Fin g → ℂ) (k : K) : dL v (algebraMap K L k) = 0 := by
    induction k using Localization.induction_on with
    | H os =>
      rcases os with ⟨o, s⟩
      have h_eq : algebraMap K L (Localization.mk o s) * algebraMap B L (algebraMap O B s.1) = algebraMap B L (algebraMap O B o) := by
        have h1 : Localization.mk o s * algebraMap O K s.1 = algebraMap O K o := by
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one]
          exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))
        have hAK (x : O) : algebraMap K L (algebraMap O K x) = algebraMap B L (algebraMap O B x) := by
          rw [IsScalarTower.algebraMap_apply K (Localization M) L]
          have h1' : (algebraMap K (Localization M)) (algebraMap O K x) = algebraMap B (Localization M) (algebraMap O B x) := by
            change e_loc ((1 : B) ⊗ₜ[O] algebraMap O K x) = algebraMap B (Localization M) (algebraMap O B x)
            rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]; exact e_loc.commutes (algebraMap O B x)
          rw [h1', ← IsScalarTower.algebraMap_apply B (Localization M) L]
        rw [← hAK s.1, ← hAK o, ← map_mul, h1]
      have h_app := congrArg (dL v) h_eq
      rw [hdL_mul, hdL_B, hdL_B, h_base, h_base, mul_zero, zero_add, hevL_B] at h_app
      exact (mul_eq_zero.mp h_app).resolve_left fun h0 ↦ nonZeroDivisors.ne_zero s.2 (hOB (hev₀ (by simpa using h0)))
  let Θ : (Fin g → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun v i ↦ dL v (algebraMap (Localization M) L (ψ (MvPolynomial.X i)))
      map_add' := fun v w ↦ by ext i; simpa using hdL_lin 1 v w _
      map_smul' := fun c v ↦ by
        ext i
        have h0 := hdL_lin 1 0 0 (algebraMap (Localization M) L (ψ (MvPolynomial.X i)))
        simp only [smul_zero, add_zero, one_mul] at h0
        have h0' : dL 0 (algebraMap (Localization M) L (ψ (MvPolynomial.X i))) = 0 := by linear_combination -h0
        have h1 := hdL_lin c v 0 (algebraMap (Localization M) L (ψ (MvPolynomial.X i)))
        rw [add_zero, h0', add_zero] at h1; simpa using h1 }
  have hΘ_inj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let E := IntermediateField.adjoin K (Set.range fun i : Fin s ↦ algebraMap (Localization M) L (ψ (MvPolynomial.X i)))
    have hE_zero : ∀ x : E, dL v (x : L) = 0 := by
      let S_sub : Subfield L :=
        { carrier := {x : L | dL v x = 0}
          mul_mem' := fun {a b} ha hb ↦ by change dL v (a * b) = 0; rw [hdL_mul, show dL v a = 0 from ha, show dL v b = 0 from hb, mul_zero, mul_zero, add_zero]
          one_mem' := by change dL v 1 = 0; rw [show (1 : L) = algebraMap B L 1 from (map_one _).symm, hdL_B, hδ_one]
          add_mem' := fun {a b} ha hb ↦ by change dL v (a + b) = 0; rw [hdL_add, show dL v a = 0 from ha, show dL v b = 0 from hb, add_zero]
          zero_mem' := hdL_zero v
          neg_mem' := fun {a} ha ↦ by change dL v (-a) = 0; rw [hdL_neg, show dL v a = 0 from ha, neg_zero]
          inv_mem' := fun {a} ha ↦ by change dL v a⁻¹ = 0; rw [hdL_inv, show dL v a = 0 from ha, neg_zero, zero_div] }
      let E' : IntermediateField K L := { S_sub with algebraMap_mem' := fun k ↦ hdL_K v k }
      have h_le : E ≤ E' := IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦ by
        rw [← hi]; exact congrFun hv i
      exact fun x ↦ h_le x.2
    have h_alg_EL : Algebra.IsAlgebraic E L := by
      constructor
      intro x
      have h_int_a (a : Localization M) : IsAlgebraic E (algebraMap (Localization M) L a) := by
        obtain ⟨q, hq_mon, hqa⟩ := hψ_int a
        have h_mv (p : MvPolynomial (Fin s) K) : algebraMap (Localization M) L (ψ p) ∈ E := by
          induction p using MvPolynomial.induction_on with
          | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]; exact E.algebraMap_mem c
          | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact E.add_mem hp₁ hp₂
          | mul_X p i hp => rw [map_mul, map_mul]; exact E.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
        let fE : MvPolynomial (Fin s) K →+* E :=
          { toFun := fun p ↦ ⟨algebraMap (Localization M) L (ψ p), h_mv p⟩
            map_one' := by ext; simp
            map_mul' := fun _ _ ↦ by ext; simp
            map_zero' := by ext; simp
            map_add' := fun _ _ ↦ by ext; simp }
        refine IsIntegral.isAlgebraic ⟨q.map fE, hq_mon.map _, ?_⟩
        rw [Polynomial.eval₂_map]; have h_ev := congrArg (algebraMap (Localization M) L) hqa
        rw [Polynomial.hom_eval₂, map_zero] at h_ev; exact h_ev
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (Localization M) x
      exact (h_int_a a).mul (h_int_a b).inv
    have _ : CharZero E := ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) (by simpa using congrArg (fun x : E ↦ evL (x : L)) h)⟩
    refine h_inj v fun b ↦ (hdL_B v b).symm.trans ?_
    have hdL_pow (x : L) (n : ℕ) : dL v (x ^ n) = (n : ℂ) * evL x ^ (n - 1) * dL v x := by
      induction n with
      | zero => rw [pow_zero, (map_one (algebraMap B L)).symm, hdL_B, hδ_one]; simp
      | succ n ih =>
        rw [pow_succ, hdL_mul, ih, map_pow]
        rcases n with _ | n
        · simp
        · simp only [Nat.cast_succ, Nat.succ_sub_one]; rw [pow_succ]; ring
    have hdL_eval (x : L) (q : Polynomial E) : dL v (q.aeval x) = evL (q.derivative.aeval x) * dL v x := by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hdL_add, hp₁, hp₂]; ring
      | monomial n c =>
        have hc0 : dL v (algebraMap (↥E) L c) = 0 := hE_zero c
        simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
        rw [hdL_mul, hdL_pow, hc0, mul_zero, add_zero, map_mul, map_mul, map_mul, map_natCast, map_natCast, map_pow]; ring
    have h_sep := (Algebra.IsSeparable.isSeparable E (algebraMap B L b)).aeval_derivative_ne_zero (minpoly.aeval E (algebraMap B L b))
    have h0 := hdL_eval (algebraMap B L b) (minpoly E (algebraMap B L b))
    rw [minpoly.aeval E _, hdL_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left fun h0' ↦ h_sep (hevL_inj (h0'.trans (map_zero _).symm))
  have hgs : g ≤ s := by simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hΘ_inj
  exact (WithBot.coe_le_coe.mpr (mod_cast hgs)).trans hs_le

def pullbackIsoBase {Y S Z Z' : Scheme.{0}} (f : Y ⟶ S) (g : Z ⟶ S) (g' : Z' ⟶ S)
    (e : Z' ≅ Z) (he : e.hom ≫ g = g') : pullback f g' ≅ pullback f g where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.hom) (by simp [he, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.inv) (by simp [← he, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

def pullbackIsoLeft {Y Y' S Z : Scheme.{0}} (f : Y ⟶ S) (f' : Y' ⟶ S) (g : Z ⟶ S)
    (e : Y' ≅ Y) (he : e.hom ≫ f = f') : pullback f' g ≅ pullback f g where
  hom := pullback.lift (pullback.fst _ _ ≫ e.hom) (pullback.snd _ _) (by simp [he, pullback.condition])
  inv := pullback.lift (pullback.fst _ _ ≫ e.inv) (pullback.snd _ _) (by simp [← he, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

def pullbackCompIso {X Y S Z : Scheme.{0}} (h : X ⟶ Y) (s : Y ⟶ S) (g : Z ⟶ S) :
    pullback (h ≫ s) g ≅ pullback (pullback.snd g s) h :=
  pullbackSymmetry (h ≫ s) g ≪≫ (pullbackLeftPullbackSndIso g s h).symm

lemma topologicalKrullDim_pullback_le_of_isOpenImmersion {X Y S Z : Scheme.{0}}
    (h : X ⟶ Y) (s : Y ⟶ S) (g : Z ⟶ S) [IsOpenImmersion h] :
    topologicalKrullDim (pullback (h ≫ s) g : Scheme.{0}) ≤ topologicalKrullDim (pullback s g : Scheme.{0}) := by
  rw [(pullbackCompIso h s g).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have _ : IsOpenImmersion (pullback.fst (pullback.snd g s) h) := inferInstance
  exact (pullback.fst (pullback.snd g s) h).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    (pullbackSymmetry g s).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.le

lemma topologicalKrullDim_pullback_le_of_isIntegralHom {X Y S Z : Scheme.{0}}
    (h : X ⟶ Y) (s : Y ⟶ S) (g : Z ⟶ S) [IsIntegralHom h] :
    topologicalKrullDim (pullback (h ≫ s) g : Scheme.{0}) ≤ topologicalKrullDim (pullback s g : Scheme.{0}) := by
  rw [(pullbackCompIso h s g).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have _ : IsIntegralHom (pullback.fst (pullback.snd g s) h) := inferInstance
  exact (topologicalKrullDim_le_of_isIntegralHom (pullback.fst (pullback.snd g s) h)).trans
    (pullbackSymmetry g s).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.le

end Lib.HilbertModularForms.Geometry.Engine
