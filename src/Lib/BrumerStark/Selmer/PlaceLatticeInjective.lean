module

public import Lib.BrumerStark.Selmer.ToRayDualMap
import Lib.BrumerStark.Selmer.IdealAction
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Flatness of `minusGroupRing` and Injectivity of `placeLatticeToSelmer`

Proves:
* `flat_minusGroupRing`: `minusGroupRing A G c` is flat over `MonoidAlgebra ℤ G` whenever `A` is
  flat over `ℤ`, `c * c = 1`, and `IsUnit (2 : A)`.
* `placeLatticeToSelmer_injective`: `placeLatticeToSelmer F H S T` is injective whenever
  `Disjoint S T`.
* `placeLatticeToSelmer_baseChange_injective`: DK Lemma 3.1 injectivity of
  `R_A ⊗ Y_{H,S} → R_A ⊗ Sel_S^T(H)` over `R_A = minusGroupRing A G c` whenever
  `Disjoint S T`, `Module.Flat ℤ A`, and `IsUnit (2 : A)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark

section FlatMinusGroupRing

/-- For any commutative group `G` and flat `ℤ`-algebra `A`, `MonoidAlgebra A G` is flat over
`MonoidAlgebra ℤ G`. -/
lemma flat_monoidAlgebra_of_flat_int (G A : Type*) [CommGroup G] [CommRing A] [Module.Flat ℤ A] :
    Module.Flat (MonoidAlgebra ℤ G) (MonoidAlgebra A G) := by
  let Λ := MonoidAlgebra ℤ G
  let toLin : (Λ ⊗[ℤ] A) →ₗ[Λ] MonoidAlgebra A G :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r ↦
          { toFun := fun a ↦ a • MonoidAlgebra.mapRingHom G (algebraMap ℤ A) r
            map_add' := fun _ _ ↦ add_smul _ _ _
            map_smul' := fun n a ↦ by
              rw [RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul, mul_smul,
                Algebra.smul_def, Algebra.smul_def, map_intCast] }
        map_add' := fun r₁ r₂ ↦ LinearMap.ext fun a ↦ by simp [map_add, smul_add]
        map_smul' := fun s r ↦ LinearMap.ext fun a ↦ by
          change a • MonoidAlgebra.mapRingHom G (algebraMap ℤ A) (s * r) =
            s • (a • MonoidAlgebra.mapRingHom G (algebraMap ℤ A) r)
          rw [map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          change (algebraMap A (MonoidAlgebra A G) a) *
              (MonoidAlgebra.mapRingHom G (algebraMap ℤ A) s *
                MonoidAlgebra.mapRingHom G (algebraMap ℤ A) r) =
            (MonoidAlgebra.mapRingHom G (algebraMap ℤ A) s) *
              (algebraMap A (MonoidAlgebra A G) a *
                MonoidAlgebra.mapRingHom G (algebraMap ℤ A) r)
          ring }
  let invFun : MonoidAlgebra A G → Λ ⊗[ℤ] A := fun x ↦
    (MonoidAlgebra.coeffAddEquiv x).sum fun g a ↦ MonoidAlgebra.single g (1 : ℤ) ⊗ₜ[ℤ] a
  have hinv_zero : invFun 0 = 0 := by
    change (MonoidAlgebra.coeffAddEquiv (0 : MonoidAlgebra A G)).sum _ = 0
    rw [map_zero, Finsupp.sum_zero_index]
  have hinv_single : ∀ (g : G) (a : A),
      invFun (MonoidAlgebra.single g a) = MonoidAlgebra.single g (1 : ℤ) ⊗ₜ[ℤ] a := fun g a ↦ by
    classical
    change (MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g a)).sum
      (fun g' a' ↦ MonoidAlgebra.single g' (1 : ℤ) ⊗ₜ[ℤ] a') = _
    have hs : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g a) = Finsupp.single g a := by
      ext h; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hs]
    exact Finsupp.sum_single_index (h := fun g' a' ↦ MonoidAlgebra.single g' (1 : ℤ) ⊗ₜ[ℤ] a')
      (TensorProduct.tmul_zero _ _)
  have hinv_add : ∀ x y : MonoidAlgebra A G, invFun (x + y) = invFun x + invFun y := fun x y ↦ by
    classical
    change (MonoidAlgebra.coeffAddEquiv (x + y)).sum _ = _
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
      (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _)
  let invAdd : MonoidAlgebra A G →+ Λ ⊗[ℤ] A := ⟨⟨invFun, hinv_zero⟩, hinv_add⟩
  have hto_tmul : ∀ (r : Λ) (a : A),
      toLin (r ⊗ₜ[ℤ] a) = a • MonoidAlgebra.mapRingHom G (algebraMap ℤ A) r := fun _ _ ↦ rfl
  let invLin : MonoidAlgebra A G →ₗ[Λ] (Λ ⊗[ℤ] A) :=
    { toFun := invFun
      map_add' := hinv_add
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply]
          induction x using MonoidAlgebra.induction_linear with
          | zero => rw [smul_zero, hinv_zero, smul_zero]
          | add x₁ x₂ h₁ h₂ => rw [smul_add, hinv_add, h₁, h₂, hinv_add, smul_add]
          | single h a =>
            have hsmul : (MonoidAlgebra.of ℤ G g) • MonoidAlgebra.single h a =
                MonoidAlgebra.single (g * h) a := by
              rw [Algebra.smul_def, MonoidAlgebra.of_apply]
              change MonoidAlgebra.mapRingHom G (algebraMap ℤ A) (MonoidAlgebra.single g 1) *
                MonoidAlgebra.single h a = _
              rw [MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.single_mul_single,
                one_mul]
            rw [hsmul, hinv_single, hinv_single]
            change MonoidAlgebra.single (g * h) (1 : ℤ) ⊗ₜ[ℤ] a =
              ((MonoidAlgebra.single g (1 : ℤ)) * MonoidAlgebra.single h (1 : ℤ)) ⊗ₜ[ℤ] a
            rw [MonoidAlgebra.single_mul_single, one_mul]
        | add r₁ r₂ h₁ h₂ =>
          rw [RingHom.id_apply] at h₁ h₂ ⊢
          rw [add_smul, hinv_add, h₁, h₂, add_smul]
        | smul n r hr =>
          rw [RingHom.id_apply] at hr ⊢
          rw [smul_assoc, smul_assoc]
          change invAdd (n • (r • x)) = _
          rw [map_zsmul]
          exact congrArg (n • ·) hr }
  let e : (Λ ⊗[ℤ] A) ≃ₗ[Λ] MonoidAlgebra A G :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp [invLin, hinv_zero]
        | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | single g a =>
          change toLin (invFun (MonoidAlgebra.single g a)) = MonoidAlgebra.single g a
          rw [hinv_single, hto_tmul, MonoidAlgebra.mapRingHom_single, map_one,
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one])
      (LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r a =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          induction r using MonoidAlgebra.induction_linear with
          | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
          | add r₁ r₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
          | single g n =>
            change invFun (toLin (MonoidAlgebra.single g n ⊗ₜ[ℤ] a)) = _
            rw [hto_tmul, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.smul_single, smul_eq_mul,
              hinv_single, eq_intCast]
            have hna : a * (n : A) = n • a := by rw [mul_comm, zsmul_eq_mul]
            rw [hna, ← TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂])
  exact Module.Flat.of_linearEquiv e.symm

/-- `minusGroupRing A G c = A[G] / (1 + c)` is flat over `ℤ[G]` whenever `A` is flat over `ℤ`,
`c * c = 1`, and `2` is a unit in `A`. -/
theorem flat_minusGroupRing {G A : Type*} [CommGroup G] [CommRing A] [Module.Flat ℤ A]
    (c : G) (hc : c * c = 1) (h2 : IsUnit (2 : A)) :
    Module.Flat (MonoidAlgebra ℤ G) (minusGroupRing A G c) := by
  have : Module.Flat (MonoidAlgebra ℤ G) (MonoidAlgebra A G) :=
    flat_monoidAlgebra_of_flat_int G A
  obtain ⟨u2, hu2⟩ := h2
  let I : Ideal (MonoidAlgebra A G) :=
    Ideal.span {MonoidAlgebra.single (1 : G) (1 : A) + MonoidAlgebra.single c (1 : A)}
  let eMinus : MonoidAlgebra A G :=
    (u2⁻¹ : Aˣ) • (MonoidAlgebra.single (1 : G) (1 : A) - MonoidAlgebra.single c (1 : A))
  have he_kill : eMinus * (MonoidAlgebra.single (1 : G) (1 : A) + MonoidAlgebra.single c (1 : A)) =
      0 := by
    dsimp only [eMinus]
    rw [smul_mul_assoc, sub_mul, mul_add, mul_add, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, hc, one_mul, mul_one, mul_one, one_mul]
    have h0 : MonoidAlgebra.single (1 : G) (1 : A) + MonoidAlgebra.single c (1 : A) -
        (MonoidAlgebra.single c (1 : A) + MonoidAlgebra.single (1 : G) (1 : A)) = 0 := by abel
    rw [h0, smul_zero]
  have he_mk : Ideal.Quotient.mk I eMinus = 1 := by
    have hc_mk : Ideal.Quotient.mk I (MonoidAlgebra.single c (1 : A)) = -1 := by
      rw [← add_eq_zero_iff_eq_neg, ← map_one (Ideal.Quotient.mk I), MonoidAlgebra.one_def,
        ← map_add, add_comm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    change Ideal.Quotient.mk I ((u2⁻¹ : Aˣ) • _) = 1
    rw [Units.smul_def, Algebra.smul_def, map_mul, map_sub, ← MonoidAlgebra.one_def, map_one,
      hc_mk, sub_neg_eq_add, one_add_one_eq_two]
    have hmap2 : (2 : minusGroupRing A G c) =
        Ideal.Quotient.mk I (algebraMap A (MonoidAlgebra A G) 2) := by
      rw [map_ofNat, map_ofNat]
    rw [hmap2, ← map_mul, ← map_mul, show ((u2⁻¹ : Aˣ) : A) * (2 : A) = 1 from by
      rw [← hu2, Units.inv_mul], map_one, map_one]
  let mulE : MonoidAlgebra A G →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra A G :=
    (LinearMap.mulLeft (MonoidAlgebra A G) eMinus).restrictScalars (MonoidAlgebra ℤ G)
  have hI_le : I.restrictScalars (MonoidAlgebra ℤ G) ≤ LinearMap.ker mulE := by
    intro x hx
    change x ∈ I at hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.mem_ker]
    change eMinus * ((MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1) * y) = 0
    rw [← mul_assoc, he_kill, zero_mul]
  let i : minusGroupRing A G c →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra A G :=
    (I.restrictScalars (MonoidAlgebra ℤ G)).liftQ mulE hI_le
  let r : MonoidAlgebra A G →ₗ[MonoidAlgebra ℤ G] minusGroupRing A G c :=
    (I.restrictScalars (MonoidAlgebra ℤ G)).mkQ
  have hri : r.comp i = LinearMap.id := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (eMinus * y) = Ideal.Quotient.mk I y
    rw [map_mul, he_mk, one_mul]
  exact Module.Flat.of_retract i r hri

end FlatMinusGroupRing

section PlaceLatticeInjective

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

private lemma not_mem_smoothingModulusT_support_of_disjoint
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : Disjoint S T)
    {w : HeightOneSpectrum (𝓞 H)} (hwS : w.under (𝓞 F) ∈ S) :
    w ∉ (smoothingModulusT F H T).support := by
  classical
  intro hwT
  rw [Modulus.mem_support_iff] at hwT
  have hex : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
      ∏ v' ∈ U, rayIdeal F H v' ≤ w.asIdeal → ∃ v' ∈ U, rayIdeal F H v' ≤ w.asIdeal := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro hle
      exact False.elim (w.isPrime.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using hle)))
    | @insert v₀ T₀ hv₀ ih =>
      intro hle
      rw [Finset.prod_insert hv₀] at hle
      by_cases h1 : rayIdeal F H v₀ ≤ w.asIdeal
      · exact ⟨v₀, Finset.mem_insert_self _ _, h1⟩
      by_cases h2 : ∏ v' ∈ T₀, rayIdeal F H v' ≤ w.asIdeal
      · obtain ⟨v', hv', hv'le⟩ := ih h2
        exact ⟨v', Finset.mem_insert_of_mem hv', hv'le⟩
      obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp h1
      obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp h2
      exact False.elim ((w.isPrime.mem_or_mem (hle (Ideal.mul_mem_mul ha hb))).elim haP hbP)
  obtain ⟨v', hv'T, hdv⟩ := hex T (Ideal.dvd_iff_le.mp hwT)
  have hv_eq : v'.asIdeal = (w.under (𝓞 F)).asIdeal :=
    (v'.isPrime.isMaximal v'.ne_bot).eq_of_le (w.under (𝓞 F)).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp hdv)
  exact Finset.disjoint_left.mp hST hwS (HeightOneSpectrum.ext hv_eq ▸ hv'T)

/-- Over `ℤ[G]`, `placeLatticeToSelmer F H S T : Y_{H,S} → Sel_S^T(H)` is injective whenever
`S` and `T` are disjoint. -/
theorem placeLatticeToSelmer_injective [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T) :
    Function.Injective (placeLatticeToSelmer F H S T) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  let G := H ≃ₐ[F] H
  let eY := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ S)).asModuleEquiv
  let eS := (selmerRep F H S T).asModuleEquiv
  let 𝔪 := smoothingModulusT F H T
  let d : HeightOneSpectrum (𝓞 H) → ℤ := fun w ↦
    if hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) then
      (eY y).coeff (Sum.inr ⟨w, hw⟩)
    else 0
  have heS_y : eS (placeLatticeToSelmer F H S T y) =
      QuotientAddGroup.mk (mkDivisorFunctional F H T d) := by
    have hgen : ∀ z : MonoidAlgebra ℤ (PlacesAbove F H ∅ S),
        eS (placeLatticeToSelmer F H S T (eY.symm z)) =
          QuotientAddGroup.mk (mkDivisorFunctional F H T fun w ↦
            if hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) then
              z.coeff (Sum.inr ⟨w, hw⟩)
            else 0) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero =>
        rw [map_zero, map_zero, map_zero]
        symm
        rw [QuotientAddGroup.eq_zero_iff]
        have h0 : mkDivisorFunctional F H T (fun w ↦
            if hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) then
              (0 : MonoidAlgebra ℤ (PlacesAbove F H ∅ S)).coeff (Sum.inr ⟨w, hw⟩)
            else 0) = 0 := by
          ext u; simp [mkDivisorFunctional]
        rw [h0]; exact (divisorFunctionals F H S T).zero_mem
      | add a b ha hb =>
        rw [map_add, map_add, map_add, ha, hb, ← QuotientAddGroup.mk_add]
        congr 1
        refine AddMonoidHom.ext fun u ↦ ?_
        set u₀ := Additive.toMul u
        have hsa : (Function.support fun w ↦
            (if hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) then
              a.coeff (Sum.inr ⟨w, hw⟩) else 0) * placeOrd w u₀.1).Finite :=
          (hasFiniteSupport_placeOrd u₀.1).subset fun w hw h0 ↦ hw (by simp [h0])
        have hsb : (Function.support fun w ↦
            (if hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) then
              b.coeff (Sum.inr ⟨w, hw⟩) else 0) * placeOrd w u₀.1).Finite :=
          (hasFiniteSupport_placeOrd u₀.1).subset fun w hw h0 ↦ hw (by simp [h0])
        change (∑ᶠ w, _ * placeOrd w u₀.1) + (∑ᶠ w, _ * placeOrd w u₀.1) =
          ∑ᶠ w, _ * placeOrd w u₀.1
        rw [← finsum_add_distrib hsa hsb]
        refine finsum_congr fun w ↦ ?_
        split_ifs <;> simp [add_mul]
      | single p n =>
        rcases p with ⟨_, hw⟩ | w
        · simp [infPlacesAbove] at hw
        · unfold placeLatticeToSelmer
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [eS.apply_symm_apply, eY.apply_symm_apply]
          change (Finsupp.linearCombination ℤ _) (Finsupp.single (Sum.inr w) n) = _
          rw [Finsupp.linearCombination_single]
          change QuotientAddGroup.mk (n • mkDivisorFunctional F H T (Pi.single w.1 1)) = _
          congr 1
          refine AddMonoidHom.ext fun u ↦ ?_
          set u₀ := Additive.toMul u
          change n • mkDivisorFunctional F H T (Pi.single w.1 1) (Additive.ofMul u₀) =
            mkDivisorFunctional F H T _ (Additive.ofMul u₀)
          rw [mkDivisorFunctional_apply, mkDivisorFunctional_apply,
            smul_eq_mul, finsum_eq_single _ w.1 (fun w' hw' ↦ by simp [Pi.single_eq_of_ne hw']),
            Pi.single_eq_same, one_mul,
            finsum_eq_single _ w.1 (fun w' hw' ↦ by
              split_ifs with hmem
              · have hne : (Sum.inr ⟨w', hmem⟩ : PlacesAbove F H ∅ S) ≠ Sum.inr w := fun h ↦
                  hw' (congrArg Subtype.val (Sum.inr.inj h))
                simp [MonoidAlgebra.coeff_single, hne.symm]
              · simp)]
          simp [w.2, MonoidAlgebra.coeff_single]
    simpa [d, eY.symm_apply_apply] using hgen (eY y)
  have hmem : mkDivisorFunctional F H T d ∈ divisorFunctionals F H S T := by
    rw [← QuotientAddGroup.eq_zero_iff, ← heS_y, hy, map_zero]
  obtain ⟨b, hb, hdb⟩ := hmem
  apply eY.injective; rw [map_zero]
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro p
  rcases p with ⟨_, hw⟩ | w
  · simp [infPlacesAbove] at hw
  · have hwS : w.1.under (𝓞 F) ∈ S :=
      Finset.mem_coe.mp ((HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w.1).mp w.2)
    have hwT : w.1 ∉ 𝔪.support := not_mem_smoothingModulusT_support_of_disjoint F H hST hwS
    let pw : idealsPrimeTo 𝔪 := ⟨w.1.unitOfPrime H, mem_idealsAway_iff.mpr fun v hv ↦ by
      rw [coe_unitOfPrime, FractionalIdeal.count_maximal_coprime H v fun (h : w.1 = v) ↦
        hwT (h.symm ▸ hv)]⟩
    obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T pw
    have heval : ∀ c : HeightOneSpectrum (𝓞 H) → ℤ,
        mkDivisorFunctional F H T c (Additive.ofMul u) =
          (Nat.card (RayClassGroup 𝔪) : ℤ) * c w.1 := fun c ↦ by
      rw [mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT]
      change mkIdealDivisorFunctionalT F H T c (Additive.ofMul (rayHom 𝔪 u)) = _
      rw [hu, ofMul_pow, map_nsmul, nsmul_eq_mul, mkIdealDivisorFunctionalT_apply,
        finsum_eq_single _ w.1 fun v hvw ↦ by
          have hv0 : FractionalIdeal.count H v (toFrac pw) = 0 := by
            change FractionalIdeal.count H v (w.1.unitOfPrime H : FractionalIdeal (𝓞 H)⁰ H) = 0
            rw [coe_unitOfPrime]
            exact FractionalIdeal.count_maximal_coprime H v fun h ↦ hvw h.symm
          rw [hv0, mul_zero],
        show FractionalIdeal.count H w.1 (toFrac pw) = 1 from by
          change FractionalIdeal.count H w.1 (w.1.unitOfPrime H : FractionalIdeal (𝓞 H)⁰ H) = 1
          rw [coe_unitOfPrime, FractionalIdeal.count_self],
        mul_one]
    have hEq := DFunLike.congr_fun hdb (Additive.ofMul u)
    rw [heval d, heval b] at hEq
    have hbw : b w.1 = 0 := hb w.1 (Or.inr ⟨w.1.under (𝓞 F), hwS, inferInstance⟩)
    rw [hbw, mul_zero] at hEq
    have hdw : d w.1 = 0 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr Nat.card_pos.ne')
      (hEq.trans (mul_zero _).symm)
    dsimp only [d] at hdw
    rw [dite_eq_left w.2] at hdw
    exact hdw

/-- **DK Lemma 3.1 (injectivity of `Y_{H,S}⁻ → Sel_S^T(H)⁻`):** when `S` and `T` are disjoint,
`NoRootsOfUnityCongOne F H T`, `Module.Flat ℤ A`, and `IsUnit (2 : A)`, the base-changed map
`R_A ⊗ Y_{H,S} → R_A ⊗ Sel_S^T(H)` is injective. -/
theorem placeLatticeToSelmer_baseChange_injective [NumberField.IsTotallyReal F]
    [NumberField.IsCMField H] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (A : Type*) [CommRing A] [Module.Flat ℤ A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    Function.Injective ((placeLatticeToSelmer F H S T).baseChange R) := by
  let _ := hT_cond1
  have : Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) :=
    flat_minusGroupRing (cmConjAut F H) (cmConjAut_mul_self F H) h2
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (placeLatticeToSelmer_injective F H S T hST)

end PlaceLatticeInjective

end Lib.BrumerStark
