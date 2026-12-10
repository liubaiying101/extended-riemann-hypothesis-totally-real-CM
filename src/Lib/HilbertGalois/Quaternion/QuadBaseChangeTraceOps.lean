module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsDown
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsSub
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamT
import Mathlib.Tactic.Lemma

/-!
# Commuting base-field Hecke operators `qbcOpDown` and spectral trace reduction on `QuadBCSubspace`

Top-level umbrella for the operator/spectral side of `QuadBaseChangeTrace`. Re-exports
`QuadBCSubspace`, `qbcOpUp`, `qbcWordTestFnUp`, and provides `qbcOpDown`, `qbcOpDown_comm`,
`qbcOpDown_apply_of_mem_cuspFormsChar`, `qbcWordTestFnDown`, and `trace_qbcOpDown_word_eq`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section DownOps

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

theorem gl2ConvOp_qbcGenTestFnDown_eq_of_mem_cuspFormsChar {d ℓ k : ℕ} (hk2 : 2 ≤ k)
    (hd : 0 < d) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 χ) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g) f =
      qbcGenOpDown F d ℓ k 𝔫 χ g f := by
  have hf_K1 : f ∈ invariantSubmodule (K1 𝔫) := (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf).1.1.1.2
  have hf_ram : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
    mem_invariantSubmodule_iff.mpr fun u hu ↦ mem_invariantSubmodule_iff.mp hf_K1 u hu.1
  have hsmul_op (c : ℂ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) (h : AdelicFn F) :
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (c • φ) h =
        c • gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ h := by
    ext z x; simp only [gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  cases g with
  | splitTAdd v _ w₁ w₂ | splitUAdd v _ w₁ w₂ =>
    have hnram := split_not_mem_quadRamSet F h2 hg.1 hg.2.1 hg.2.2.1
    rw [qbcGenTestFnDown, hsmul_op, splitHeckeTestFnDown,
      gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT F h2 (k : ℤ) 𝔫 hsplit_n hnram hf_K1]
    rfl
  | splitTMul v _ w₁ w₂ | splitUMul v _ w₁ w₂ =>
    have hnram := split_not_mem_quadRamSet F h2 hg.1 hg.2.1 hg.2.2.1
    have hT := isGL2TestFn_splitHeckeTestFnDown F (k := k) h2 𝔫 hsplit_n hnram
    rw [qbcGenTestFnDown, gl2ConvOp_gl2Conv_eq hT hT hf_ram, splitHeckeTestFnDown,
      gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT F h2 (k : ℤ) 𝔫 hsplit_n hnram hf_K1,
      gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT F h2 (k : ℤ) 𝔫 hsplit_n hnram
        (heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms _ _ _ hf)).1.1.1.2]
    rfl
  | nonSplitT w hw =>
    have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := hg
    have hv_ndvd := not_dvd_below_of_not_dvd_quadExtLevel F hw
    rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, hram, _⟩ | ⟨_, hqne, _, hnram⟩
    · simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hq, ↓reduceIte, qbcGenOpDown]
      rw [hsmul_op, gl2ConvOp_ramHeckeT_eq_heckeT_of_K1 F hd hd8 h2 hσ (k : ℤ) 𝔫 hsplit_n w hwσ hram hf_K1]
    · simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hqne, ↓reduceIte, qbcGenOpDown]
      exact gl2ConvOp_inertBase_eq_of_cuspFormsChar F hk2 h2 𝔫 hsplit_n χ hnram hv_ndvd hf

/-- Restricted base-field Hecke endomorphism `qbcOpDown` on `QuadBCSubspace`. -/
def qbcOpDown {d ℓ : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Module.End ℂ (QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀) :=
  (gl2ConvLin (quadRamBaseSubgroup F d 𝔫)
    (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2)).restrict fun _ hf ↦
      gl2ConvOp_mem_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
        (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2)
        (gl2Conv_qbcProjTestFn_comm F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀
          (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2)
          (gl2Conv_ramProjTestFn_comm_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2)) hf

lemma qbcOpDown_apply_of_mem_cuspFormsChar {d ℓ k : ℕ} (hk2 : 2 ≤ k) (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (x : QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)
    (hx : x.1 ∈ CuspFormsChar (k : ℤ) 𝔫 χ) :
    (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g x).1 = qbcGenOpDown F d ℓ k 𝔫 χ g.1 x.1 :=
  gl2ConvOp_qbcGenTestFnDown_eq_of_mem_cuspFormsChar F hk2 hd hd8 h2 hσ 𝔫 hsplit_n χ g.2 hx

lemma qbcOpDown_comm {d ℓ : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₁ g₂ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Commute (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g₁)
      (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g₂) := by
  have h1 := isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₁.2
  have h2' := isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₂.2
  ext x z g
  have hx : x.1 ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
    (quadBCSubspace_le_cuspForms F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ x.2).1.1.1.2
  change gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₁.1)
      (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₂.1) x.1) z g =
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₂.1)
      (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₁.1) x.1) z g
  rw [← gl2ConvOp_gl2Conv_eq h1 h2' hx, ← gl2ConvOp_gl2Conv_eq h2' h1 hx,
    gl2Conv_qbcGenTestFnDown_comm F hd hd8 h2 hσ 𝔫 hsplit_n g₁.2 g₂.2]

/-- Word test function on `GL₂(𝔸_F^f)` representing `qbcOpDown g₀ * (L.map qbcOpDown).prod`. -/
def qbcWordTestFnDown (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  gl2ConvNonempty (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₀.1)
    (L.map fun g ↦ qbcGenTestFnDown F d ℓ k 𝔫 g.1)

lemma isGL2TestFn_qbcWordTestFnDown {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L) :=
  isGL2TestFn_gl2ConvNonempty _ (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₀.2)
    fun φ hφ ↦ by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ
      exact isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2

/-- Exact spectral trace reduction for any word `g₀ * ∏ L` on `QuadBCSubspace`. -/
theorem trace_qbcOpDown_word_eq {d ℓ : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    let V := QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    haveI : FiniteDimensional ℂ V :=
      finiteDimensional_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    haveI : FiniteDimensional ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)) :=
      finiteDimensional_cuspForms_quadRamBase F d (k : ℤ) 𝔫
    let φ_tot := gl2Conv (quadRamBaseSubgroup F d 𝔫)
      (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
    let hφ_tot : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_tot :=
      isGL2TestFn_gl2Conv (isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀)
        (isGL2TestFn_qbcWordTestFnDown F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L)
    LinearMap.trace ℂ V (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g₀ *
      (L.map (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)).prod) =
    LinearMap.trace ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫))
      ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ_tot).restrict
        fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ_tot hf) := by
  intro V φ_tot hφ_tot
  have hword := isGL2TestFn_qbcWordTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₀ L
  have hcomm_ram : ∀ (a : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}),
      gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫)
          (qbcWordTestFnDown F d ℓ k 𝔫 a M) =
        gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcWordTestFnDown F d ℓ k 𝔫 a M)
          (ramProjTestFn F d h2 𝔫) := fun a M ↦ by
    induction M generalizing a with
    | nil => exact gl2Conv_ramProjTestFn_comm_qbcGenTestFnDown F hd hd8 h2 hσ 𝔫 hsplit_n a.2
    | cons b rest ih =>
      have hR := isGL2TestFn_ramProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n
      have ha := isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n a.2
      have hrest := isGL2TestFn_qbcWordTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n b rest
      change gl2Conv _ _ (gl2Conv _ _ (qbcWordTestFnDown F d ℓ k 𝔫 b rest)) =
        gl2Conv _ (gl2Conv _ _ (qbcWordTestFnDown F d ℓ k 𝔫 b rest)) _
      rw [← gl2Conv_assoc F hR ha hrest,
        gl2Conv_ramProjTestFn_comm_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n a.2,
        gl2Conv_assoc F ha hR hrest, ih b, ← gl2Conv_assoc F ha hrest hR]
  have hcomm := gl2Conv_qbcProjTestFn_comm F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀ hword (hcomm_ram g₀ L)
  have hop_eq : qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g₀ *
        (L.map (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)).prod =
      (gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hword).restrict
        fun _ hf ↦ gl2ConvOp_mem_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hword hcomm hf := by
    ext x z g
    have hfold : ∀ M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid},
        ((M.map fun h ↦ qbcGenTestFnDown F d ℓ k 𝔫 h.1).foldr
          (fun φ acc ↦ gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ acc) x.1) =
        (((M.map (qbcOpDown F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)).prod) x).1 := fun M ↦ by
      induction M with
      | nil => rfl
      | cons b rest ih =>
        simp only [List.map_cons, List.foldr_cons, List.prod_cons, ih, mul_apply_eq_comp]; rfl
    have heq := gl2ConvOp_gl2ConvNonempty (quadRamBaseSubgroup F d 𝔫)
      (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₀.2)
      (L := L.map fun h ↦ qbcGenTestFnDown F d ℓ k 𝔫 h.1)
      (fun φ hφ ↦ by
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hφ
        exact isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n h.2)
      (quadBCSubspace_le_cuspForms F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ x.2).1.1.1.2
    rw [hfold L] at heq
    exact (congrFun (congrFun heq z) g).symm
  rw [hop_eq]
  exact trace_restrict_quadBCSubspace_eq F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hrep₀ hword hcomm

end DownOps

end Lib.HilbertGalois
