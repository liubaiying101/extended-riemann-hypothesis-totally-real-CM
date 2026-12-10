module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondAdeles2
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondBridge
public import Lib.HilbertModularForms.Geometry.Engine.RatPolDataTransport
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `[F : ℚ] = 1` Transport Equivalences (`RayClassGroup`, `QExpansion`, `C_pkSpace`, `constTermMap`)

Constructs exact isomorphisms between invariants of a totally real number field `F` with
`[F : ℚ] = 1` (via `FinrankOneCore F`) and `ℚ`: `absNorm`, `cuspRootOrder`, `IsAdmissibleWeight`,
`NarrowRayClassGroup`, `QExpansion`, `C_pkSpace`, `formsOverChar`, and `constTermMap`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section BasicInvariants

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem finrankOneAbsNorm_eq (C : FinrankOneCore F) (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map C.eO.toRingHom) = Ideal.absNorm I := by
  let f₁ : 𝓞 F →+* 𝓞 ℚ ⧸ I.map C.eO.toRingHom :=
    (Ideal.Quotient.mk (I.map C.eO.toRingHom)).comp C.eO.toRingHom
  let f₂ : 𝓞 ℚ →+* 𝓞 F ⧸ I :=
    (Ideal.Quotient.mk I).comp C.eO.symm.toRingHom
  let g₁ : (𝓞 F ⧸ I) →+* (𝓞 ℚ ⧸ I.map C.eO.toRingHom) :=
    Ideal.Quotient.lift I f₁ fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let g₂ : (𝓞 ℚ ⧸ I.map C.eO.toRingHom) →+* (𝓞 F ⧸ I) :=
    Ideal.Quotient.lift (I.map C.eO.toRingHom) f₂ fun b hb ↦ by
      change Ideal.Quotient.mk I (C.eO.symm b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ C.eO.surjective).mp hb
      simpa using ha
  let eQ : (𝓞 F ⧸ I) ≃+* (𝓞 ℚ ⧸ I.map C.eO.toRingHom) :=
    { toFun := g₁
      invFun := g₂
      left_inv := fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        dsimp [g₁, g₂]
        erw [Ideal.Quotient.lift_mk]
        change Ideal.Quotient.mk I (C.eO.symm (C.eO a)) = Ideal.Quotient.mk I a
        rw [C.eO.symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        dsimp [g₁, g₂]
        erw [Ideal.Quotient.lift_mk]
        change Ideal.Quotient.mk (I.map C.eO.toRingHom) (C.eO (C.eO.symm b)) =
          Ideal.Quotient.mk (I.map C.eO.toRingHom) b
        rw [C.eO.apply_symm_apply]
      map_mul' := map_mul g₁
      map_add' := map_add g₁ }
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr eQ.toEquiv).symm

theorem finrankOneCuspRootOrder_eq (C : FinrankOneCore F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    cuspRootOrder p (finrankOneIdealEquiv C 𝔫) = cuspRootOrder p 𝔫 := by
  simp only [cuspRootOrder]
  change Ideal.absNorm (𝔫.1.map C.eO.toRingHom) /
      p ^ (Ideal.absNorm (𝔫.1.map C.eO.toRingHom)).factorization p =
    Ideal.absNorm 𝔫.1 / p ^ (Ideal.absNorm 𝔫.1).factorization p
  rw [finrankOneAbsNorm_eq]

/-- Prime spectrum bijection `HeightOneSpectrum (𝓞 ℚ) ≃ HeightOneSpectrum (𝓞 F)` from `C.eO`. -/
def finrankOnePlaceEquiv (C : FinrankOneCore F) :
    HeightOneSpectrum (𝓞 ℚ) ≃ HeightOneSpectrum (𝓞 F) where
  toFun v :=
    ⟨v.asIdeal.comap C.eO.toRingHom, v.isPrime.comap _, fun h ↦
      v.ne_bot (Ideal.ext fun y ↦ ⟨fun hy ↦ by
        have h0 : C.eO.symm y = 0 := Ideal.mem_bot.mp
          (h ▸ Ideal.mem_comap.mpr (by simpa using hy))
        rw [Ideal.mem_bot]
        exact C.eO.symm.injective (h0.trans (map_zero C.eO.symm).symm),
        fun hy ↦ by rw [Ideal.mem_bot] at hy; rw [hy]; exact zero_mem _⟩)⟩
  invFun w :=
    ⟨w.asIdeal.comap C.eO.symm.toRingHom, w.isPrime.comap _, fun h ↦
      w.ne_bot (Ideal.ext fun y ↦ ⟨fun hy ↦ by
        have h0 : C.eO y = 0 := Ideal.mem_bot.mp
          (h ▸ Ideal.mem_comap.mpr (by simpa using hy))
        rw [Ideal.mem_bot]
        exact C.eO.injective (h0.trans (map_zero C.eO).symm),
        fun hy ↦ by rw [Ideal.mem_bot] at hy; rw [hy]; exact zero_mem _⟩)⟩
  left_inv v := HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    change C.eO (C.eO.symm x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
    simp)
  right_inv w := HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    change C.eO.symm (C.eO x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    simp)

theorem mem_placeEquiv_iff (C : FinrankOneCore F) (v : HeightOneSpectrum (𝓞 ℚ)) (a : 𝓞 F) :
    a ∈ (finrankOnePlaceEquiv C v).asIdeal ↔ C.eO a ∈ v.asIdeal := Iff.rfl

theorem placeEquiv_dvd_iff (C : FinrankOneCore F) (v : HeightOneSpectrum (𝓞 ℚ))
    (I : Ideal (𝓞 F)) :
    v.asIdeal ∣ I.map C.eO.toRingHom ↔ (finrankOnePlaceEquiv C v).asIdeal ∣ I := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
  refine ⟨fun h a ha ↦ ?_, fun h b hb ↦ ?_⟩
  · exact (mem_placeEquiv_iff C v a).mpr (h (Ideal.mem_map_of_mem _ ha))
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ C.eO.surjective).mp hb
    exact h ha

lemma ideal_finiteMultiplicity {K : Type} [Field K] [NumberField K]
    (u : HeightOneSpectrum (𝓞 K)) (𝔪 : (Ideal (𝓞 K))⁰) :
    FiniteMultiplicity u.asIdeal 𝔪.1 := by
  have hne : u.asIdeal ≠ ⊤ := u.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm u.asIdeal := by
    rcases Nat.lt_trichotomy (Ideal.absNorm u.asIdeal) 1 with h | h | h
    · exact absurd (Ideal.absNorm_eq_zero_iff.mp (Nat.lt_one_iff.mp h)) u.ne_bot
    · exact absurd (Ideal.absNorm_eq_one_iff.mp h) hne
    · exact h
  refine ⟨Ideal.absNorm 𝔪.1, fun hdvd ↦ ?_⟩
  have hle := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [map_pow] at hle
  have hpow : Ideal.absNorm 𝔪.1 + 1 < Ideal.absNorm u.asIdeal ^ (Ideal.absNorm 𝔪.1 + 1) :=
    Nat.lt_pow_self h2
  have h0 : 0 < Ideal.absNorm 𝔪.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero 𝔪.2))
  have hle' := Nat.le_of_dvd h0 hle
  omega

private lemma ideal_map_finset_prod {R S ι : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (s : Finset ι) (f : ι → Ideal R) :
    (∏ i ∈ s, f i).map e.toRingHom = ∏ i ∈ s, (f i).map e.toRingHom := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr (by
      simpa using Ideal.mem_map_of_mem e.toRingHom (Submodule.mem_top : (1 : R) ∈ ⊤))
  | @insert i s hi ih => rw [Finset.prod_insert hi, Ideal.map_mul, ih, Finset.prod_insert hi]

private lemma coe_finset_prod_nzd {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → (Ideal R)⁰) :
    ((∏ i ∈ s, f i : (Ideal R)⁰) : Ideal R) = ∏ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Submonoid.coe_mul, ih, Finset.prod_insert hi]

theorem exponent_placeEquiv_eq (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (narrowRayModulus (finrankOneIdealEquiv C 𝔫)).exponent v =
      (narrowRayModulus 𝔫).exponent (finrankOnePlaceEquiv C v) := by
  let w := finrankOnePlaceEquiv C v
  have hpow (n : ℕ) : (v.asIdeal ^ n ∣ (finrankOneIdealEquiv C 𝔫).1) ↔ (w.asIdeal ^ n ∣ 𝔫.1) := by
    have hmap : (w.asIdeal ^ n).map C.eO.toRingHom = v.asIdeal ^ n := by
      rw [Ideal.map_pow]; congr 1
      exact Ideal.ext fun b ↦ by
        rw [Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective]
        exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (mem_placeEquiv_iff C v a).mp ha,
          fun hb ↦ ⟨C.eO.symm b, (mem_placeEquiv_iff C v _).mpr (by simpa using hb),
            C.eO.apply_symm_apply b⟩⟩
    rw [← hmap, Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    refine ⟨fun h a ha ↦ ?_, fun h b hb ↦ ?_⟩
    · have h' : C.eO a ∈ (w.asIdeal ^ n).map C.eO.toRingHom := h (Ideal.mem_map_of_mem _ ha)
      obtain ⟨a', ha', ha_eq⟩ :=
        (Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective).mp h'
      rwa [← C.eO.injective ha_eq]
    · obtain ⟨a, ha, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective).mp hb
      exact Ideal.mem_map_of_mem _ (h ha)
  have hfin_q := ideal_finiteMultiplicity v (finrankOneIdealEquiv C 𝔫)
  have hfin_f := ideal_finiteMultiplicity w 𝔫
  have hexp_q (n : ℕ) : n ≤ (narrowRayModulus (finrankOneIdealEquiv C 𝔫)).exponent v ↔
      v.asIdeal ^ n ∣ (finrankOneIdealEquiv C 𝔫).1 := by
    rw [Modulus.exponent_eq_multiplicity]
    exact hfin_q.pow_dvd_iff_le_multiplicity.symm
  have hexp_f (n : ℕ) : n ≤ (narrowRayModulus 𝔫).exponent w ↔ w.asIdeal ^ n ∣ 𝔫.1 := by
    rw [Modulus.exponent_eq_multiplicity]
    exact hfin_f.pow_dvd_iff_le_multiplicity.symm
  refine le_antisymm ?_ ?_
  · exact (hexp_f _).mpr ((hpow _).mp ((hexp_q _).mp le_rfl))
  · exact (hexp_q _).mpr ((hpow _).mpr ((hexp_f _).mp le_rfl))

theorem finrankOnePPartIdeal (C : FinrankOneCore F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    (pPartIdeal p (finrankOneIdealEquiv C 𝔫)).1 = (pPartIdeal p 𝔫).1.map C.eO.toRingHom := by
  classical
  simp only [pPartIdeal, coe_finset_prod_nzd]
  rw [ideal_map_finset_prod]
  refine Finset.prod_bij (fun v _ ↦ finrankOnePlaceEquiv C v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Modulus.mem_support_iff] at hv ⊢
    refine ⟨(placeEquiv_dvd_iff C v 𝔫.1).mp hv.1, ?_⟩
    rw [mem_placeEquiv_iff, map_natCast]
    exact hv.2
  · intro v₁ _ v₂ _ h; exact (finrankOnePlaceEquiv C).injective h
  · intro w hw
    simp only [Finset.mem_filter, Modulus.mem_support_iff] at hw ⊢
    refine ⟨(finrankOnePlaceEquiv C).symm w, ⟨?_, ?_⟩, (finrankOnePlaceEquiv C).apply_symm_apply w⟩
    · change ((finrankOnePlaceEquiv C).symm w).asIdeal ∣ 𝔫.1.map C.eO.toRingHom
      rw [placeEquiv_dvd_iff, (finrankOnePlaceEquiv C).apply_symm_apply]; exact hw.1
    · rw [show ((p : 𝓞 ℚ)) = C.eO (p : 𝓞 F) from (map_natCast C.eO p).symm]
      change C.eO (p : 𝓞 F) ∈ w.asIdeal.comap C.eO.symm.toRingHom
      simpa using hw.2
  · intro v _
    change (primeIdeal0 v).1 ^ (narrowRayModulus (finrankOneIdealEquiv C 𝔫)).exponent v =
      ((primeIdeal0 (finrankOnePlaceEquiv C v)).1 ^
        (narrowRayModulus 𝔫).exponent (finrankOnePlaceEquiv C v)).map C.eO.toRingHom
    rw [exponent_placeEquiv_eq, Ideal.map_pow]
    congr 1
    exact Ideal.ext fun b ↦ by
      change b ∈ v.asIdeal ↔ b ∈ (finrankOnePlaceEquiv C v).asIdeal.map C.eO.toRingHom
      rw [Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective]
      exact ⟨fun hb ↦ ⟨C.eO.symm b, (mem_placeEquiv_iff C v _).mpr (by simpa using hb),
          C.eO.apply_symm_apply b⟩,
        fun ⟨a, ha, hab⟩ ↦ hab ▸ (mem_placeEquiv_iff C v a).mp ha⟩

theorem finrankOneIsAdmissibleWeight_iff (C : FinrankOneCore F) (p k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (B : Type) [AddCommGroup B] :
    IsAdmissibleWeight p k 𝔫 B ↔ IsAdmissibleWeight p k (finrankOneIdealEquiv C 𝔫) B := by
  simp only [IsAdmissibleWeight, finrankOnePPartIdeal]
  refine or_congr_right (or_congr_right ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩)
  · let uF : (𝓞 F)ˣ := Units.map C.eO.symm.toMonoidHom u
    have huF : (uF : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 := by
      obtain ⟨a, ha, haeq⟩ := (Ideal.mem_map_iff_of_surjective _ C.eO.surjective).mp hu
      have : (uF : 𝓞 F) - 1 = a := C.eO.injective (by simpa [uF] using haeq.symm)
      rwa [this]
    have hpos := h uF huF
    have hnorm : Algebra.norm ℚ ((u : 𝓞 ℚ) : ℚ) = Algebra.norm ℚ ((uF : 𝓞 F) : F) := by
      rw [C.hnorm]
      simp [uF, ← C.heO]
    rwa [hnorm]
  · let uℚ : (𝓞 ℚ)ˣ := Units.map C.eO.toMonoidHom u
    have huℚ : (uℚ : 𝓞 ℚ) - 1 ∈ (pPartIdeal p 𝔫).1.map C.eO.toRingHom := by
      have : (uℚ : 𝓞 ℚ) - 1 = C.eO ((u : 𝓞 F) - 1) := by simp [uℚ]
      rw [this]; exact Ideal.mem_map_of_mem _ hu
    have hpos := h uℚ huℚ
    have hnorm : Algebra.norm ℚ ((u : 𝓞 F) : F) = Algebra.norm ℚ ((uℚ : 𝓞 ℚ) : ℚ) := by
      rw [C.hnorm]
      simp [uℚ, C.heO]
    rwa [hnorm]

end BasicInvariants

section RayClassTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Fractional ideal equivalence `FractionalIdeal (𝓞 F)⁰ F ≃* FractionalIdeal (𝓞 ℚ)⁰ ℚ` from `C`. -/
def finrankOneFracEquiv (C : FinrankOneCore F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ ≃* (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ :=
  let toFrac : FractionalIdeal (𝓞 F)⁰ F →* FractionalIdeal (𝓞 ℚ)⁰ ℚ :=
    { toFun := fun I ↦
        { val :=
            { carrier := C.e '' (I : Set F)
              zero_mem' := ⟨0, I.1.zero_mem, map_zero C.e⟩
              add_mem' := fun hx hy ↦ by
                obtain ⟨a, ha, hae⟩ := hx
                obtain ⟨b, hb, hbe⟩ := hy
                exact ⟨a + b, I.1.add_mem ha hb, by rw [← hae, ← hbe, map_add]⟩
              smul_mem' := fun c _ hx ↦ by
                obtain ⟨a, ha, hae⟩ := hx
                exact ⟨C.eO.symm c • a, I.1.smul_mem _ ha, by
                  rw [← hae, Algebra.smul_def, Algebra.smul_def, map_mul, ← C.heO,
                    C.eO.apply_symm_apply]⟩ }
          property := by
            obtain ⟨d, hd0, hd⟩ := I.2
            refine ⟨C.eO d, mem_nonZeroDivisors_of_ne_zero fun h ↦
              nonZeroDivisors.ne_zero hd0 (C.eO.injective (h.trans (map_zero C.eO).symm)),
              fun y ⟨x, hx, hxy⟩ ↦ ?_⟩
            obtain ⟨a, ha⟩ := hd x hx
            have hcoeO (r : 𝓞 F) : algebraMap (𝓞 ℚ) ℚ (C.eO r) = C.e (algebraMap (𝓞 F) F r) :=
              C.heO r
            exact ⟨C.eO a, by
              rw [← hxy, Algebra.smul_def, hcoeO, hcoeO, ← map_mul, ← Algebra.smul_def, ha]⟩ }
      map_one' := FractionalIdeal.ext fun y ↦ by
        change y ∈ (C.e '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ↔
          y ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : Set ℚ)
        simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_one_iff]
        refine ⟨fun ⟨x, ⟨a, ha⟩, hxy⟩ ↦ ⟨C.eO a, by
            change ((C.eO a : 𝓞 ℚ) : ℚ) = y
            change (a : F) = x at ha
            rw [← hxy, ← ha]; exact C.heO a⟩,
          fun ⟨b, hb⟩ ↦ ⟨(C.eO.symm b : F), ⟨C.eO.symm b, rfl⟩, by
            change (b : ℚ) = y at hb
            rw [← C.heO, C.eO.apply_symm_apply, hb]⟩⟩
      map_mul' := fun I J ↦ FractionalIdeal.ext fun y ↦ by
        change y ∈ (C.e '' (I * J : Set F)) ↔ _
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
        · rw [← hxy]
          exact FractionalIdeal.mul_induction_on hx
            (fun a ha b hb ↦ by
              rw [map_mul]
              exact FractionalIdeal.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
            (fun _ _ hx₁ hx₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂)
        · exact FractionalIdeal.mul_induction_on hy
            (fun _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ ↦
              ⟨a * b, FractionalIdeal.mul_mem_mul ha hb, by rw [← hae, ← hbe, map_mul]⟩)
            (fun _ _ ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ ↦
              ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [← hy₁, ← hy₂, map_add]⟩) }
  let invFrac : FractionalIdeal (𝓞 ℚ)⁰ ℚ →* FractionalIdeal (𝓞 F)⁰ F :=
    { toFun := fun J ↦
        { val :=
            { carrier := C.e.symm '' (J : Set ℚ)
              zero_mem' := ⟨0, J.1.zero_mem, map_zero C.e.symm⟩
              add_mem' := fun hx hy ↦ by
                obtain ⟨a, ha, hae⟩ := hx
                obtain ⟨b, hb, hbe⟩ := hy
                exact ⟨a + b, J.1.add_mem ha hb, by rw [← hae, ← hbe, map_add]⟩
              smul_mem' := fun c _ hx ↦ by
                obtain ⟨a, ha, hae⟩ := hx
                refine ⟨C.eO c • a, J.1.smul_mem _ ha, ?_⟩
                rw [← hae, Algebra.smul_def, Algebra.smul_def, map_mul]
                congr 1
                change C.e.symm ((C.eO c : ℚ)) = (c : F)
                rw [C.heO, C.e.symm_apply_apply] }
          property := by
            obtain ⟨d, hd0, hd⟩ := J.2
            refine ⟨C.eO.symm d, mem_nonZeroDivisors_of_ne_zero fun h ↦
              nonZeroDivisors.ne_zero hd0 (C.eO.symm.injective (h.trans (map_zero C.eO.symm).symm)),
              fun y ⟨x, hx, hxy⟩ ↦ ?_⟩
            obtain ⟨a, ha⟩ := hd x hx
            have hcoeO' (r : 𝓞 ℚ) :
                algebraMap (𝓞 F) F (C.eO.symm r) = C.e.symm (algebraMap (𝓞 ℚ) ℚ r) :=
              C.e.injective (by simp [← C.heO])
            exact ⟨C.eO.symm a, by
              rw [← hxy, Algebra.smul_def, hcoeO', hcoeO', ← map_mul, ← Algebra.smul_def, ha]⟩ }
      map_one' := FractionalIdeal.ext fun x ↦ by
        change x ∈ (C.e.symm '' ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : Set ℚ)) ↔
          x ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)
        simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_one_iff]
        refine ⟨fun ⟨y, ⟨b, hb⟩, hyx⟩ ↦ ⟨C.eO.symm b, C.e.injective (by
            change C.e (C.eO.symm b : F) = C.e x
            change (b : ℚ) = y at hb
            rw [← C.heO, C.eO.apply_symm_apply, hb, ← hyx, C.e.apply_symm_apply])⟩,
          fun ⟨a, ha⟩ ↦ ⟨(C.eO a : ℚ), ⟨C.eO a, rfl⟩, C.e.injective (by
            change (a : F) = x at ha
            rw [C.e.apply_symm_apply, C.heO, ha])⟩⟩
      map_mul' := fun I J ↦ FractionalIdeal.ext fun x ↦ by
        change x ∈ (C.e.symm '' (I * J : Set ℚ)) ↔ _
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rw [← hyx]
          exact FractionalIdeal.mul_induction_on hy
            (fun a ha b hb ↦ by
              rw [map_mul]
              exact FractionalIdeal.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
            (fun _ _ hy₁ hy₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂)
        · exact FractionalIdeal.mul_induction_on hx
            (fun _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ ↦
              ⟨a * b, FractionalIdeal.mul_mem_mul ha hb, by rw [← hae, ← hbe, map_mul]⟩)
            (fun _ _ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩ ↦
              ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [← hx₁, ← hx₂, map_add]⟩) }
  { toFun := Units.map toFrac
    invFun := Units.map invFrac
    left_inv I := Units.ext (FractionalIdeal.ext fun x ↦ by
      change (∃ y ∈ (C.e '' (I.1 : Set F)), C.e.symm y = x) ↔ x ∈ I.1
      exact ⟨fun ⟨y, ⟨x', hx', hy⟩, h⟩ ↦ by rwa [← h, ← hy, C.e.symm_apply_apply],
        fun hx ↦ ⟨C.e x, ⟨x, hx, rfl⟩, C.e.symm_apply_apply x⟩⟩)
    right_inv J := Units.ext (FractionalIdeal.ext fun y ↦ by
      change (∃ x ∈ (C.e.symm '' (J.1 : Set ℚ)), C.e x = y) ↔ y ∈ J.1
      exact ⟨fun ⟨x, ⟨y', hy', hx⟩, h⟩ ↦ by rwa [← h, ← hx, C.e.apply_symm_apply],
        fun hy ↦ ⟨C.e.symm y, ⟨y, hy, rfl⟩, C.e.apply_symm_apply y⟩⟩)
    map_mul' _ _ := map_mul _ _ _ }

end RayClassTransport

end Lib.HilbertModularForms.Geometry.Engine
