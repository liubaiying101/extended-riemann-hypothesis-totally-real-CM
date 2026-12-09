module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finiteness of `B₀`, `B`, and `B^p` (DK §9.4–§9.5)

Establishes that `B₀` and `B` are finitely generated `R_Ψ`-modules (hence `B^p` is a finite
abelian `ℓ`-group killed by `ℓ^m`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section CocycleFinite

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

omit [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma exists_denom_mul_mem_range (G : OrdinaryHilbertGaloisRepDatum E)
    {ι : Type*} (S : Finset ι) (z : ι → TotalFrac G) :
    ∃ d : G.Mbar → G.O', (∀ f, d f ≠ 0) ∧
      ∀ i ∈ S, ∀ f, ∃ y : G.O',
        algebraMap G.O' (FractionRing G.O') (d f) * (z i).val f =
          algebraMap G.O' (FractionRing G.O') y := by
  classical
  have h1 : ∀ (i : ι) (f : G.Mbar), ∃ num den : G.O', den ≠ 0 ∧
      algebraMap G.O' (FractionRing G.O') den * (z i).val f =
        algebraMap G.O' (FractionRing G.O') num := by
    intro i f
    obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective G.O' ((z i).val f)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hmap0 : algebraMap G.O' (FractionRing G.O') den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective G.O' (FractionRing G.O'))).mpr hden0
    refine ⟨num, den, hden0, ?_⟩
    rw [← hdiv, mul_div_cancel₀ _ hmap0]
  choose num den hden0 hmul using h1
  refine ⟨fun f ↦ ∏ i ∈ S, den i f,
    fun f ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden0 i f,
    fun i hi f ↦ ⟨(∏ j ∈ S.erase i, den j f) * num i f, ?_⟩⟩
  change algebraMap G.O' (FractionRing G.O') (∏ j ∈ S, den j f) * (z i).val f = _
  rw [← Finset.mul_prod_erase S (fun j ↦ den j f) hi, map_mul, mul_comm (algebraMap _ _ (den i f)),
    mul_assoc, hmul i f, ← map_mul]

omit [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private theorem finite_restrictScalars_of_clearing [IsDomain O] [IsDiscreteValuationRing O]
    (M : Submodule E.Tsub (TotalFrac G))
    (D : G.Mbar → G.O') (hD0 : ∀ f, D f ≠ 0)
    (hclear : ∀ x ∈ M, ∀ f, ∃ y : G.O',
      algebraMap G.O' (FractionRing G.O') (D f) * x.val f =
        algebraMap G.O' (FractionRing G.O') y) :
    Module.Finite (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
      (M.restrictScalars (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) := by
  classical
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let M_RΨ : Submodule RΨ (TotalFrac G) := M.restrictScalars RΨ
  let _ : Algebra O (TotalFrac G) :=
    ((TotalFrac.ofTtildeHom G).comp (algebraMap O E.Ttilde)).toAlgebra
  have _ : IsScalarTower O RΨ (TotalFrac G) :=
    IsScalarTower.of_algebraMap_eq fun o ↦ by
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply O RΨ E.Ttilde]
  let M_O : Submodule O (TotalFrac G) := M_RΨ.restrictScalars O
  let D_tot : TotalFrac G := ⟨fun f ↦ algebraMap G.O' (FractionRing G.O') (D f)⟩
  have hD_unit : IsUnit D_tot := (TotalFrac.isUnit_iff D_tot).mpr fun f ↦
    (map_ne_zero_iff _ (IsFractionRing.injective G.O' (FractionRing G.O'))).mpr (hD0 f)
  have hy_spec : ∀ x : M_O, ∀ f : G.Mbar, ∃ y : G.O',
      algebraMap G.O' (FractionRing G.O') (D f) * x.1.val f =
        algebraMap G.O' (FractionRing G.O') y :=
    fun x f ↦ hclear x.1 x.2 f
  choose y hy using hy_spec
  let φ : M_O →ₗ[O] (G.Mbar → G.O') :=
    { toFun := y
      map_add' := fun a b ↦ funext fun f ↦ IsFractionRing.injective G.O' (FractionRing G.O') <| by
        rw [Pi.add_apply, map_add, ← hy (a + b) f, ← hy a f, ← hy b f]
        simp [mul_add]
      map_smul' := fun o a ↦ funext fun f ↦ IsFractionRing.injective G.O' (FractionRing G.O') <| by
        rw [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, map_mul, ← hy (o • a) f, ← hy a f]
        have ho : ((o • a : M_O).1).val f =
            algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' o) * a.1.val f := by
          change (((TotalFrac.ofTtildeHom G (algebraMap O E.Ttilde o)) * a.1).val f) = _
          simp only [TotalFrac.val_mul, TotalFrac.ofTtildeHom, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, AlgHom.commutes]
        rw [ho]
        ring }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    apply Subtype.ext
    apply hD_unit.mul_left_cancel
    ext f
    have habf : y a f = y b f := congrFun hab f
    change algebraMap G.O' (FractionRing G.O') (D f) * a.1.val f =
      algebraMap G.O' (FractionRing G.O') (D f) * b.1.val f
    rw [hy a f, hy b f, habf]
  have _ : Module.Finite O G.O' := G.finite
  have _ : Module.Finite O (G.Mbar → G.O') := Module.Finite.pi
  have _ : IsNoetherian O M_O := isNoetherian_of_injective φ hφ_inj
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := M_O)).mp inferInstance
  refine Module.Finite.iff_fg.mpr ⟨s, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr fun z hz ↦ ?_
    change z ∈ M_O
    rw [← hs]
    exact Submodule.subset_span hz
  · intro z hz
    have hz' : z ∈ Submodule.span O (s : Set (TotalFrac G)) := by rwa [hs]
    have hle : Submodule.span O (s : Set (TotalFrac G)) ≤
        (Submodule.span RΨ (s : Set (TotalFrac G))).restrictScalars O :=
      Submodule.span_le.mpr fun w hw ↦ Submodule.subset_span hw
    exact hle hz'

private def clearingSubmodule (G : OrdinaryHilbertGaloisRepDatum E) (D : G.Mbar → G.O') :
    Submodule E.Tsub (TotalFrac G) where
  carrier := {x | ∀ f, ∃ y : G.O',
    algebraMap G.O' (FractionRing G.O') (D f) * x.val f =
      algebraMap G.O' (FractionRing G.O') y}
  zero_mem' := fun f ↦ ⟨0, by simp⟩
  add_mem' := fun ha hb f ↦ by
    obtain ⟨ya, hya⟩ := ha f
    obtain ⟨yb, hyb⟩ := hb f
    exact ⟨ya + yb, by rw [TotalFrac.val_add, mul_add, hya, hyb, map_add]⟩
  smul_mem' := fun t x hx f ↦ by
    obtain ⟨y, hy⟩ := hx f
    refine ⟨G.eig f t.1 * y, ?_⟩
    change algebraMap G.O' (FractionRing G.O') (D f) *
        ((TotalFrac.ofTtildeHom G t.1 * x).val f) = _
    rw [TotalFrac.val_mul, mul_left_comm, hy, map_mul]
    rfl

private def wrenchBasisEntry (W : WrenchData E G) :
    (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → TotalFrac G
  | Sum.inl p => ((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) p.1 p.2
  | Sum.inr p => ((W.Q : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) p.1 p.2

private lemma b_mem_clearingSubmodule (W : WrenchData E G) {d : G.Mbar → G.O'}
    (hd : ∀ p, ∀ f, ∃ y : G.O',
      algebraMap G.O' (FractionRing G.O') (d f) * (wrenchBasisEntry W p).val f =
        algebraMap G.O' (FractionRing G.O') y)
    (σ : Gal(New.Ω/F)) :
    W.b σ ∈ clearingSubmodule G (fun f ↦ d f * d f) := by
  intro f
  let R₀ := (algebraMap G.O' (FractionRing G.O')).range
  have hQinv : ∀ i j, algebraMap G.O' (FractionRing G.O') (d f) *
      (((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) i j).val f ∈ R₀ :=
    fun i j ↦ by
      obtain ⟨y, hy⟩ := hd (Sum.inl (i, j)) f
      exact ⟨y, hy.symm⟩
  have hQ : ∀ i j, algebraMap G.O' (FractionRing G.O') (d f) *
      (((W.Q : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) i j).val f ∈ R₀ :=
    fun i j ↦ by
      obtain ⟨y, hy⟩ := hd (Sum.inr (i, j)) f
      exact ⟨y, hy.symm⟩
  have hρ : ∀ i j, ((ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) i j).val f ∈ R₀ := fun i j ↦
    ⟨(G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i j, rfl⟩
  have hsum : algebraMap G.O' (FractionRing G.O') (d f * d f) * (W.b σ).val f ∈ R₀ := by
    rw [WrenchData.b, W.ρDiag_apply]
    simp only [Matrix.mul_apply, TotalFrac.val_add, TotalFrac.val_mul, Fin.sum_univ_two,
      Fin.isValue, map_mul]
    have hterm : ∀ k l : Fin 2,
        (algebraMap G.O' (FractionRing G.O') (d f) *
          algebraMap G.O' (FractionRing G.O') (d f)) *
          ((((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 l).val f *
            ((ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) l k).val f *
            (((W.Q : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) k 1).val f) ∈
          R₀ := fun k l ↦ by
      have heq : (algebraMap G.O' (FractionRing G.O') (d f) *
          algebraMap G.O' (FractionRing G.O') (d f)) *
          ((((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 l).val f *
            ((ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) l k).val f *
            (((W.Q : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) k 1).val f) =
          (algebraMap G.O' (FractionRing G.O') (d f) *
            (((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 l).val f) *
            ((ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) l k).val f *
            (algebraMap G.O' (FractionRing G.O') (d f) *
              (((W.Q : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) k 1).val f) := by
        ring
      rw [heq]
      exact R₀.mul_mem (R₀.mul_mem (hQinv 0 l) (hρ l k)) (hQ k 1)
    rw [mul_add]
    refine R₀.add_mem ?_ ?_
    · rw [add_mul, mul_add]
      exact R₀.add_mem (hterm 0 0) (hterm 0 1)
    · rw [add_mul, mul_add]
      exact R₀.add_mem (hterm 1 0) (hterm 1 1)
  obtain ⟨y, hy⟩ := hsum
  exact ⟨y, hy.symm⟩

/-- `B₀` is finitely generated over `R_Ψ` (DK Lemma 9.9 opening, `dk.txt L4119–4121`). -/
theorem finite_B0 [IsDomain O] [IsDiscreteValuationRing O]
    (W : WrenchData E G) :
    Module.Finite (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (B0_RΨ W) := by
  obtain ⟨d, hd0, hd⟩ := exists_denom_mul_mem_range G Finset.univ (wrenchBasisEntry W)
  refine finite_restrictScalars_of_clearing (B0 W) (fun f ↦ d f * d f)
    (fun f ↦ mul_ne_zero (hd0 f) (hd0 f)) ?_
  have hle : B0 W ≤ clearingSubmodule G (fun f ↦ d f * d f) :=
    Submodule.span_le.mpr fun x ⟨σ, hσ⟩ ↦
      hσ ▸ b_mem_clearingSubmodule W (fun p ↦ hd p (Finset.mem_univ p)) σ
  exact fun x hx ↦ hle hx

/-- `B` is finitely generated over `R_Ψ`. -/
theorem finite_B [IsDomain O] [IsDiscreteValuationRing O]
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Module.Finite (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (B_RΨ W hSram) := by
  classical
  let entry : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕ Sram → TotalFrac G
    | Sum.inl p => wrenchBasisEntry W p
    | Sum.inr v => W.A_over_C v.1 (mem_asIdeal_of_mem_Sram D hSram v.2)
  obtain ⟨d, hd0, hd⟩ := exists_denom_mul_mem_range G Finset.univ entry
  refine finite_restrictScalars_of_clearing (B W hSram) (fun f ↦ d f * d f)
    (fun f ↦ mul_ne_zero (hd0 f) (hd0 f)) ?_
  have hb : B0 W ≤ clearingSubmodule G (fun f ↦ d f * d f) :=
    Submodule.span_le.mpr fun x ⟨σ, hσ⟩ ↦
      hσ ▸ b_mem_clearingSubmodule W (fun p ↦ hd (Sum.inl p) (Finset.mem_univ _)) σ
  have hAC : Submodule.span E.Tsub
      (Set.range fun v : Sram ↦ W.A_over_C v.1 (mem_asIdeal_of_mem_Sram D hSram v.2)) ≤
      clearingSubmodule G (fun f ↦ d f * d f) := by
    refine Submodule.span_le.mpr fun x ⟨v, hv⟩ ↦ ?_
    subst hv
    intro f
    obtain ⟨y, hy⟩ := hd (Sum.inr v) (Finset.mem_univ _) f
    refine ⟨d f * y, ?_⟩
    rw [map_mul, mul_assoc, hy, ← map_mul]
  have hle : B W hSram ≤ clearingSubmodule G (fun f ↦ d f * d f) := sup_le hb hAC
  exact fun x hx ↦ hle hx

/-- `B^p` is a finite abelian `ℓ`-group (killed by `ℓ^m`). -/
theorem finite_Bp [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Finite (Bp W hSram) ∧ ∀ x : Bp W hSram, (ℓ ^ m) • x = 0 := by
  have hkill : ∀ x : Bp W hSram, (ℓ ^ m) • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Brel W hSram) x
    change (ℓ ^ m) • (Brel W hSram).mkQ y = 0
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change ((ℓ ^ m) • y : TotalFrac G) ∈ BrelK W hSram
    have hy_mem : ((ℓ ^ m) • y : TotalFrac G) = ((ℓ : TotalFrac G) ^ m) * (y : TotalFrac G) := by
      rw [nsmul_eq_mul, Nat.cast_pow]
    rw [hy_mem]
    exact (le_sup_right : _ ≤ BrelK W hSram) (Submodule.subset_span ⟨y.1, y.2, rfl⟩)
  refine ⟨?_, hkill⟩
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  have _ : Module.Finite RΨ (B_RΨ W hSram) := finite_B W hSram
  have _ : Module.Finite RΨ (Bp W hSram) := Module.Finite.quotient _ (Brel W hSram)
  have _ : Finite (H ≃ₐ[F] H) := inferInstance
  have _ : Module.Finite O RΨ := by
    classical
    refine Module.finite_def.mpr ⟨(Set.finite_range fun g : H ≃ₐ[F] H ↦
      Ideal.Quotient.mk (annihilatorIdeal θ)
        (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O)))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, Submodule.eq_top_iff']
    intro r
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r₁
    induction r₀ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
    | single g o =>
      have hsingle : Ideal.Quotient.mk (annihilatorIdeal θ)
          (Ideal.Quotient.mk _ (MonoidAlgebra.single g o)) =
          o • Ideal.Quotient.mk (annihilatorIdeal θ)
            (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O))) := by
        change Ideal.Quotient.mkₐ O (annihilatorIdeal θ)
            (Ideal.Quotient.mkₐ O _ (MonoidAlgebra.single g o)) =
          o • Ideal.Quotient.mkₐ O (annihilatorIdeal θ)
            (Ideal.Quotient.mkₐ O _ (MonoidAlgebra.single g (1 : O)))
        rw [show MonoidAlgebra.single g o = o • MonoidAlgebra.single g (1 : O) by
          simp [MonoidAlgebra.smul_single], map_smul, map_smul]
      rw [hsingle]
      exact Submodule.smul_mem _ o (Submodule.subset_span ⟨g, rfl⟩)
  have _ : Module.Finite ℤ_[ℓ] RΨ := Module.Finite.trans O _
  let _ : Module ℤ_[ℓ] (Bp W hSram) := Module.compHom (Bp W hSram) (algebraMap ℤ_[ℓ] RΨ)
  have _ : IsScalarTower ℤ_[ℓ] RΨ (Bp W hSram) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.Finite ℤ_[ℓ] (Bp W hSram) := Module.Finite.trans RΨ _
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := Bp W hSram)
  let f : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] Bp W hSram :=
    Fintype.linearCombination ℤ_[ℓ] s
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  let π := PadicInt.toZModPow (p := ℓ) m
  have hπ_surj : Function.Surjective π := ZMod.ringHom_surjective π
  let lift : (Fin n → ZMod (ℓ ^ m)) → (Fin n → ℤ_[ℓ]) :=
    fun z i ↦ Classical.choose (hπ_surj (z i))
  have hlift : ∀ z i, π (lift z i) = z i :=
    fun z i ↦ Classical.choose_spec (hπ_surj (z i))
  have hf_ker : ∀ x : Fin n → ℤ_[ℓ], (∀ i, π (x i) = 0) → f x = 0 := by
    intro x hx
    have hex : ∀ i, ∃ y : ℤ_[ℓ], x i = (ℓ : ℤ_[ℓ]) ^ m * y := by
      intro i
      have hmem : x i ∈ RingHom.ker π := hx i
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
      exact hmem
    choose y hy using hex
    have hxeq : x = (ℓ ^ m : ℕ) • y := by
      ext i
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, hy i]
    rw [hxeq, map_nsmul, hkill]
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
  refine Finite.of_surjective (fun z ↦ f (lift z)) fun b ↦ ?_
  obtain ⟨x, rfl⟩ := hf_surj b
  refine ⟨fun i ↦ π (x i), ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact hf_ker (lift (fun i ↦ π (x i)) - x) fun i ↦ by
    rw [Pi.sub_apply, map_sub, hlift (fun j ↦ π (x j)) i, sub_self]

end CocycleFinite

end Lib.BrumerStark.Ribet
