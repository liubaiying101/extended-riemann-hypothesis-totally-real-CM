module

public import Lib.BrumerStark.Interface.IndistinguishableRibet
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper for `ModuleSetup`

Proves `RibetInput`-independent lemmas for `Lib.BrumerStark.DyadicRibet.ModuleSetup`.
-/

@[expose] public section

noncomputable section

open scoped Matrix MonoidAlgebra

namespace Lib.BrumerStark.DyadicRibet.ModuleSetupHelper

lemma gl_mul_inv {𝕋 : Type} [CommRing 𝕋] (M₀ : GL (Fin 2) (FractionRing 𝕋)) :
    (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *
      (((M₀⁻¹ : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma gl_inv_mul {𝕋 : Type} [CommRing 𝕋] (M₀ : GL (Fin 2) (FractionRing 𝕋)) :
    (((M₀⁻¹ : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))) *
      (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem adapted_htr {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (M₀ : GL (Fin 2) (FractionRing 𝕋)) (g : 𝒢) :
    ∃ t : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) t =
        Matrix.trace ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
          Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
      t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I := by
  rcases htr g with ⟨t, ht1, ht2⟩
  refine ⟨t, ht1.trans ?_, ht2⟩
  simp only [Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, gl_mul_inv, one_mul]

theorem adapted_hdet {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    (M₀ : GL (Fin 2) (FractionRing 𝕋)) (g : 𝒢) :
    ∃ d : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) d =
        ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
          Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
      d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I := by
  rcases hdet g with ⟨d, hd1, hd2⟩
  refine ⟨d, hd1.trans ?_, hd2⟩
  simp only [Units.val_mul, Matrix.det_mul]
  rw [mul_comm (((M₀⁻¹ : GL (Fin 2) (FractionRing 𝕋)) :
      Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))).det _,
    mul_assoc, ← Matrix.det_mul, gl_inv_mul, Matrix.det_one, mul_one]

theorem adapted_hirr {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋))
    (hirr : ∀ w : Fin 2 → FractionRing 𝕋,
      (∀ g : 𝒢, ∃ a : FractionRing 𝕋, (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w = a • w) → w = 0)
    (M₀ : GL (Fin 2) (FractionRing 𝕋)) (w : Fin 2 → FractionRing 𝕋)
    (hw : ∀ g : 𝒢, ∃ a : FractionRing 𝕋,
      ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
        Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w = a • w) : w = 0 := by
  have hw' : (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w = 0 := by
    refine hirr _ fun g ↦ ?_
    rcases hw g with ⟨a, ha⟩
    have hconj : (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *
        (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) =
        (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *
          ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
            Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) := by
      simp only [Units.val_mul, ← mul_assoc, gl_mul_inv, one_mul]
    exact ⟨a, by rw [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul]⟩
  calc w = (1 : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w := by simp
    _ = ((((M₀⁻¹ : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))) *
          (M₀ : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))) *ᵥ w := by rw [gl_inv_mul]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]

theorem adapted_hfin {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋))
    (hfin : Module.Finite 𝕋 (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
      (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)))))
    (M₀ : GL (Fin 2) (FractionRing 𝕋)) :
    Module.Finite 𝕋 (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
      ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
        Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)))) := by
  let conj : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) →ₗ[𝕋]
      Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) :=
    { toFun := fun A ↦ ↑M₀⁻¹ * A * ↑M₀
      map_add' := fun A B ↦ by simp [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp }
  have hspan : Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
      ((M₀⁻¹ * ρ g * M₀ : GL (Fin 2) (FractionRing 𝕋)) :
        Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))) =
      Submodule.map conj (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
        (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan]
  exact Module.Finite.map _ conj

theorem nonempty_datum_of_adapted {𝕋 : Type} [CommRing 𝕋] [IsLocalRing 𝕋]
    [IsNoetherianRing 𝕋] [IsReduced 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    {ρ ρ' : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)} {χ ψ : 𝒢 →* 𝕋ˣ} {ι : Type}
    {𝒢v : ι → Subgroup 𝒢} {v₀ : ι} (M₀ : GL (Fin 2) (FractionRing 𝕋))
    (hρ' : ∀ g : 𝒢, ρ' g = M₀⁻¹ * ρ g * M₀)
    (h : Nonempty (IndistinguishableRibetDatum 𝕋 I ρ' χ ψ 𝒢v v₀)) :
    Nonempty (IndistinguishableRibetDatum 𝕋 I ρ χ ψ 𝒢v v₀) := by
  rcases h with ⟨hd⟩
  let conj : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) →ₗ[𝕋]
      Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) :=
    { toFun := fun A ↦ ↑M₀⁻¹ * A * ↑M₀
      map_add' := fun A B ↦ by simp [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp }
  have hgen : ∀ g : 𝒢, conj (ribetDeltaGen ρ ψ g) = ribetDeltaGen ρ' ψ g := by
    intro g
    simp [conj, ribetDeltaGen, hρ' g, Units.val_mul, mul_sub, sub_mul, mul_assoc]
  have hmap : ∀ x ∈ ribetDelta ρ ψ, conj x ∈ ribetDelta ρ' ψ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hg => rcases hg with ⟨g, rfl⟩; rw [hgen g]; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  let e : ribetDelta ρ ψ →ₗ[𝕋] ribetDelta ρ' ψ := conj.restrict hmap
  have hcoc : ∀ g : 𝒢, ribetCocycle ρ ψ (hd.lam.comp e) g =
      ribetCocycle ρ' ψ hd.lam g := fun g ↦ by
    simp only [ribetCocycle, LinearMap.comp_apply]
    congr 2; exact Subtype.ext (hgen g)
  refine ⟨{
    N := hd.N, instAddCommGroup := hd.instAddCommGroup, instModule := hd.instModule
    finite := hd.finite, lam := hd.lam.comp e, y := hd.y
    cocycle := fun g h ↦ by simp only [hcoc]; exact hd.cocycle g h
    cocycle_v₀ := fun σ hσ ↦ by rw [hcoc]; exact hd.cocycle_v₀ σ hσ
    cocycle_local := fun v hv σ hσ ↦ by rw [hcoc]; exact hd.cocycle_local v hv σ hσ
    span_eq_top := by
      have hr : Set.range (ribetCocycle ρ ψ (hd.lam.comp e)) =
          Set.range (ribetCocycle ρ' ψ hd.lam) := by ext x; simp [hcoc]
      rw [hr]; exact hd.span_eq_top
    fitting_le := hd.fitting_le }⟩

theorem det_add_fin_two {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

def rhoAlgHom {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) :
    MonoidAlgebra 𝕋 𝒢 →ₐ[𝕋] Matrix (Fin 2) (Fin 2) (FractionRing 𝕋) :=
  MonoidAlgebra.lift 𝕋 _ 𝒢 ((Units.coeHom _).comp ρ)

def chiAlgHom {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢] (χ : 𝒢 →* 𝕋ˣ) :
    MonoidAlgebra 𝕋 𝒢 →ₐ[𝕋] 𝕋 :=
  MonoidAlgebra.lift 𝕋 𝕋 𝒢 ((Units.coeHom 𝕋).comp χ)

def psiAlgHom {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢] (ψ : 𝒢 →* 𝕋ˣ) :
    MonoidAlgebra 𝕋 𝒢 →ₐ[𝕋] 𝕋 :=
  MonoidAlgebra.lift 𝕋 𝕋 𝒢 ((Units.coeHom 𝕋).comp ψ)

lemma lemma73_trace {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (t : MonoidAlgebra 𝕋 𝒢) :
    ∃ tr : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) tr = (rhoAlgHom ρ t).trace ∧
      tr - (chiAlgHom χ t + psiAlgHom ψ t) ∈ I := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b iha ihb =>
    rcases iha with ⟨ta, ha1, ha2⟩; rcases ihb with ⟨tb, hb1, hb2⟩
    refine ⟨ta + tb, by simp [ha1, hb1], ?_⟩
    convert I.add_mem ha2 hb2 using 1; simp only [map_add]; ring
  | single g c =>
    rcases htr g with ⟨tg, htg1, htg2⟩
    refine ⟨c * tg, ?_, ?_⟩
    · rw [rhoAlgHom, MonoidAlgebra.lift_single, MonoidHom.coe_comp, Function.comp_apply,
        Units.coeHom_apply, Matrix.trace_smul, Algebra.smul_def, map_mul, htg1]
    · have : c * tg - (chiAlgHom χ (MonoidAlgebra.single g c) +
          psiAlgHom ψ (MonoidAlgebra.single g c)) =
          c * (tg - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋))) := by
        simp [chiAlgHom, psiAlgHom]; ring
      rw [this]; exact I.mul_mem_left c htg2

theorem lemma73_trace_det {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    (t : MonoidAlgebra 𝕋 𝒢) :
    (∃ tr : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) tr = (rhoAlgHom ρ t).trace ∧
        tr - (chiAlgHom χ t + psiAlgHom ψ t) ∈ I) ∧
    (∃ dt : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) dt = (rhoAlgHom ρ t).det ∧
        dt - chiAlgHom χ t * psiAlgHom ψ t ∈ I) := by
  refine ⟨lemma73_trace ρ χ ψ htr t, ?_⟩
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | single g c =>
    rcases hdet g with ⟨dg, hdg1, hdg2⟩
    refine ⟨c * c * dg, ?_, ?_⟩
    · simp only [rhoAlgHom, MonoidAlgebra.lift_single, MonoidHom.coe_comp, Function.comp_apply,
        Units.coeHom_apply, ← algebraMap_smul (FractionRing 𝕋) c, Matrix.det_smul,
        Fintype.card_fin, ← hdg1, map_mul, sq]
    · have : c * c * dg - chiAlgHom χ (MonoidAlgebra.single g c) *
          psiAlgHom ψ (MonoidAlgebra.single g c) =
          (c * c) * (dg - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋)) := by
        simp [chiAlgHom, psiAlgHom]; ring
      rw [this]; exact I.mul_mem_left _ hdg2
  | add a b iha ihb =>
    rcases iha with ⟨da, hda1, hda2⟩; rcases ihb with ⟨db, hdb1, hdb2⟩
    rcases lemma73_trace ρ χ ψ htr a with ⟨tra, htra1, htra2⟩
    rcases lemma73_trace ρ χ ψ htr b with ⟨trb, htrb1, htrb2⟩
    rcases lemma73_trace ρ χ ψ htr (a * b) with ⟨trab, htrab1, htrab2⟩
    refine ⟨da + db + tra * trb - trab, ?_, ?_⟩
    · simp only [map_add, map_sub, map_mul, det_add_fin_two, hda1, hdb1, htra1, htrb1, htrab1]
    · have hmul : tra * trb - (chiAlgHom χ a + psiAlgHom ψ a) *
          (chiAlgHom χ b + psiAlgHom ψ b) ∈ I := by
        have : tra * trb - (chiAlgHom χ a + psiAlgHom ψ a) * (chiAlgHom χ b + psiAlgHom ψ b) =
            (tra - (chiAlgHom χ a + psiAlgHom ψ a)) * trb +
            (chiAlgHom χ a + psiAlgHom ψ a) * (trb - (chiAlgHom χ b + psiAlgHom ψ b)) := by ring
        rw [this]; exact I.add_mem (I.mul_mem_right _ htra2) (I.mul_mem_left _ htrb2)
      convert I.sub_mem (I.add_mem (I.add_mem hda2 hdb2) hmul) htrab2 using 1
      simp only [map_add, map_mul]; ring

lemma mul_deltaChi_deltaPsi_eq {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ) (g h : 𝒢) :
    ribetDeltaGen ρ χ g * ribetDeltaGen ρ ψ h =
      ribetDeltaGen ρ ψ (g * h) -
        ((ψ h : 𝕋ˣ) : 𝕋) • ribetDeltaGen ρ ψ g -
        ((χ g : 𝕋ˣ) : 𝕋) • ribetDeltaGen ρ ψ h := by
  simp only [ribetDeltaGen, map_mul, Units.val_mul, sub_mul, mul_sub, smul_sub,
    mul_smul_comm, smul_mul_assoc, one_mul, mul_one, ← smul_assoc, smul_eq_mul]
  rw [mul_comm ((ψ h : 𝕋ˣ) : 𝕋) ((ψ g : 𝕋ˣ) : 𝕋),
    mul_comm ((ψ h : 𝕋ˣ) : 𝕋) ((χ g : 𝕋ˣ) : 𝕋)]
  abel

theorem mul_deltaChi_deltaPsi_mem {𝕋 : Type} [CommRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ) (g h : 𝒢) :
    ribetDeltaGen ρ χ g * ribetDeltaGen ρ ψ h ∈ ribetDelta ρ ψ := by
  rw [mul_deltaChi_deltaPsi_eq]
  refine Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨g * h, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩))

theorem finite_ribetDelta {𝕋 : Type} [CommRing 𝕋] [IsNoetherianRing 𝕋] {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (ψ : 𝒢 →* 𝕋ˣ)
    (hfin : Module.Finite 𝕋 (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
      (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))))) :
    Module.Finite 𝕋 (ribetDelta ρ ψ) := by
  let M := Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
    (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)))
  have hle : ribetDelta ρ ψ ≤ M := Submodule.span_le.mpr fun _ ⟨g, hg⟩ ↦ hg ▸
    Submodule.sub_mem M (Submodule.subset_span ⟨g, rfl⟩)
      (Submodule.smul_mem M _ (Submodule.subset_span ⟨1, by simp⟩))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem lemma75_det {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    (t : ribetDelta ρ ψ) :
    ∃ d : 𝕋, algebraMap 𝕋 (FractionRing 𝕋) d = t.1.det ∧ d ∈ I := by
  have hlift : ∃ s : MonoidAlgebra 𝕋 𝒢, rhoAlgHom ρ s = t.1 ∧ psiAlgHom ψ s = 0 := by
    rcases t with ⟨t, ht⟩
    induction ht using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 ((ψ g : 𝕋ˣ) : 𝕋),
        by simp [rhoAlgHom, ribetDeltaGen, Algebra.smul_def], by simp [psiAlgHom]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ _ _ ha hb =>
      rcases ha with ⟨sa, ha1, ha2⟩; rcases hb with ⟨sb, hb1, hb2⟩
      exact ⟨sa + sb, by simp [ha1, hb1], by simp [ha2, hb2]⟩
    | smul c _ _ ha =>
      rcases ha with ⟨sa, ha1, ha2⟩; exact ⟨c • sa, by simp [ha1], by simp [ha2]⟩
  rcases hlift with ⟨s, hs1, hs2⟩
  rcases (lemma73_trace_det ρ χ ψ htr hdet s).2 with ⟨d, hd1, hd2⟩
  exact ⟨d, hd1.trans (congrArg Matrix.det hs1), by simpa [hs2] using hd2⟩

theorem lemma75_trace_freeAlgebra {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    {r : ℕ} (g : Fin r → 𝒢) (f : FreeAlgebra 𝕋 (Fin r))
    (hf0 : FreeAlgebra.lift 𝕋 (fun _ : Fin r ↦ (0 : 𝕋)) f = 0) :
    ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t =
        (FreeAlgebra.lift 𝕋 (fun i ↦ ribetDeltaGen ρ ψ (g i)) f).trace ∧
      t - FreeAlgebra.lift 𝕋
        (fun i ↦ ((χ (g i) : 𝕋ˣ) : 𝕋) - ((ψ (g i) : 𝕋ˣ) : 𝕋)) f ∈ I := by
  let φ : FreeAlgebra 𝕋 (Fin r) →ₐ[𝕋] MonoidAlgebra 𝕋 𝒢 :=
    FreeAlgebra.lift 𝕋 fun i ↦
      MonoidAlgebra.single (g i) (1 : 𝕋) - MonoidAlgebra.single 1 ((ψ (g i) : 𝕋ˣ) : 𝕋)
  have hrho : (rhoAlgHom ρ).comp φ = FreeAlgebra.lift 𝕋 (fun i ↦ ribetDeltaGen ρ ψ (g i)) := by
    apply FreeAlgebra.hom_ext; ext i; simp [φ, rhoAlgHom, ribetDeltaGen, Algebra.smul_def]
  have hchi : (chiAlgHom χ).comp φ = FreeAlgebra.lift 𝕋
      (fun i ↦ ((χ (g i) : 𝕋ˣ) : 𝕋) - ((ψ (g i) : 𝕋ˣ) : 𝕋)) := by
    apply FreeAlgebra.hom_ext; ext i; simp [φ, chiAlgHom]
  have hpsi : (psiAlgHom ψ).comp φ = FreeAlgebra.lift 𝕋 (fun _ : Fin r ↦ (0 : 𝕋)) := by
    apply FreeAlgebra.hom_ext; ext i; simp [φ, psiAlgHom]
  rcases (lemma73_trace_det ρ χ ψ htr hdet (φ f)).1 with ⟨t, ht1, ht2⟩
  refine ⟨t, ht1.trans (congrArg (fun M ↦ Matrix.trace (M : _)) (congrArg (· f) hrho)), ?_⟩
  have h2 : chiAlgHom χ (φ f) = FreeAlgebra.lift 𝕋
      (fun i ↦ ((χ (g i) : 𝕋ˣ) : 𝕋) - ((ψ (g i) : 𝕋ˣ) : 𝕋)) f := congrArg (· f) hchi
  have h3 : psiAlgHom ψ (φ f) = 0 := (congrArg (· f) hpsi).trans hf0
  simpa [h2, h3] using ht2

theorem lemma75_freeAlgebra_mem {𝕋 : Type} [CommRing 𝕋] {I : Ideal 𝕋} {𝒢 : Type} [Group 𝒢]
    (ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)) (χ ψ : 𝒢 →* 𝕋ˣ)
    (htr : ∀ g : 𝒢, ∃ t : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
        t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I)
    (hdet : ∀ g : 𝒢, ∃ d : 𝕋,
      algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
        d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I)
    {r : ℕ} (g : Fin r → 𝒢) (f : FreeAlgebra 𝕋 (Fin r))
    (hf0 : FreeAlgebra.lift 𝕋 (fun _ : Fin r ↦ (0 : 𝕋)) f = 0)
    (hrel : FreeAlgebra.lift 𝕋 (fun k ↦ ribetDeltaGen ρ ψ (g k)) f = 0) :
    -FreeAlgebra.lift 𝕋
      (fun k ↦ ((χ (g k) : 𝕋ˣ) : 𝕋) - ((ψ (g k) : 𝕋ˣ) : 𝕋)) f ∈ I := by
  rcases lemma75_trace_freeAlgebra ρ χ ψ htr hdet g f hf0 with ⟨t, ht1, ht2⟩
  have ht0 : t = 0 := IsFractionRing.injective 𝕋 (FractionRing 𝕋) (by
    rw [ht1, hrel, Matrix.trace_zero, map_zero])
  simpa [ht0, zero_sub] using ht2

end Lib.BrumerStark.DyadicRibet.ModuleSetupHelper
