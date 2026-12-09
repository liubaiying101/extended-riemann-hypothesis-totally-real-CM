module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLevelBase
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.IndefTraceMatchCentralizer
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Level reduction `K₁(𝔪) → K₁(𝔫)` for `quadRamConjAvg` and `quadRamK1Avg`
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
/-- Normalized `K₁(𝔫) / quadRamBaseSubgroup`-conjugation average. -/
def quadRamK1Avg (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) :
    GL (Fin 2) (New.𝔸f F) → ℂ := fun x ↦
  ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ)⁻¹ *
    ∑' k : K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫),
      φ (k.out.1⁻¹ * x * k.out.1)

omit [NumberField.IsTotallyReal F] in
lemma finite_K1_quot_quadRamBase (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :=
  finite_quotient_of_isOpen_isCompact F (isOpen_quadRamBaseSubgroup F d 𝔫) (isCompact_level1 F 𝔫.1)

/-- Exact level-change identity from `[K_ram : K'']⁻¹` times the `K₁(𝔪)`-level orbital sum of
`quadRamConjAvg` to `[K₁(𝔫) : K_ram] / [Z_{K₁(𝔫)} : Z_{K₁(𝔪)}]` times the `K₁(𝔫)`-level orbital
sum of `quadRamK1Avg`. -/
theorem ramBase_orbital_eq_K1_quadRamK1Avg (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ) :
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
      ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        (gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹ *
          quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) =
    ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) /
      ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ) *
      ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) (K1 𝔫) (elemCentralizer δ)),
        (genStabCard (diagEmb (F := F)) (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          quadRamK1Avg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) := by
  let 𝔪 := quadRamModulus F d 𝔫
  let K_𝔪 := K1 𝔪; let K_𝔫 := K1 𝔫
  let K_ram := quadRamBaseSubgroup F d 𝔫; let K'' := quadRamCore F d 𝔫
  let Z_𝔪 := gl2CenterUnitsIn 𝔪; let Z_𝔫 := gl2CenterUnitsIn 𝔫
  let T := elemCentralizer δ
  have hK_ram_le : K_ram ≤ K_𝔫 := inf_le_left
  have hZ_le : Z_𝔪 ≤ Z_𝔫 := inf_le_inf_left _ (Subgroup.comap_mono (K1_quadRamModulus_le F d 𝔫))
  have hZ_cent : ∀ z ∈ Z_𝔫, ∀ h : GL (Fin 2) F, z * h = h * z := fun z ⟨⟨a, ha⟩, _⟩ h ↦ by
    rw [← ha]; apply Units.ext; ext i j
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hZ_comm : ∀ z ∈ Z_𝔫, ∀ a : GL (Fin 2) (New.𝔸f F), diagEmb z * a = a * diagEmb z :=
    fun z ⟨⟨a, ha⟩, _⟩ g ↦ by
      rw [← ha]; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm]
  have hZ_𝔪_le_K'' : Z_𝔪 ≤ T ⊓ K''.comap diagEmb := fun z hz ↦
    ⟨hZ_cent z (hZ_le hz) δ, by
      obtain ⟨⟨a, ha⟩, hKm⟩ := hz
      exact mem_quadRamCore_of_diag_eq F d 𝔫 hKm (by
        rw [← ha]; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar])⟩
  have _ : Finite (K_𝔪 ⧸ K''.subgroupOf K_𝔪) :=
    finite_quotient_of_isOpen_isCompact F (isOpen_quadRamCore F d 𝔫) (isCompact_level1 F 𝔪.1)
  have _ : Finite (K_ram ⧸ K''.subgroupOf K_ram) := finite_quadRamBaseQuot F d 𝔫
  have _ : Finite (K_𝔫 ⧸ K_ram.subgroupOf K_𝔫) := finite_K1_quot_quadRamBase F d 𝔫
  have hfin_Zm_Zn : Finite (Z_𝔫 ⧸ Z_𝔪.subgroupOf Z_𝔫) := by
    have _ : Finite (K_𝔫 ⧸ K_𝔪.subgroupOf K_𝔫) :=
      finite_quotient_of_isOpen_isCompact F (isOpen_level1 F (quadRamModulus_ne_bot F d 𝔫))
        (isCompact_level1 F 𝔫.1)
    let f_z : (Z_𝔫 ⧸ Z_𝔪.subgroupOf Z_𝔫) → (K_𝔫 ⧸ K_𝔪.subgroupOf K_𝔫) :=
      Quotient.map' (fun z : Z_𝔫 ↦ (⟨diagEmb z.1, z.2.2⟩ : K_𝔫)) fun a b hab ↦ by
        have h1 := QuotientGroup.leftRel_apply.mp hab
        exact QuotientGroup.leftRel_apply.mpr (by
          show (diagEmb a.1)⁻¹ * diagEmb b.1 ∈ K_𝔪
          rw [← map_inv, ← map_mul]; exact h1.2)
    refine Finite.of_injective f_z fun a b hab ↦ ?_
    induction a using Quotient.inductionOn' with | h z₁ =>
    induction b using Quotient.inductionOn' with | h z₂ =>
    exact QuotientGroup.eq.mpr ⟨(Z_𝔫.mul_mem (Z_𝔫.inv_mem z₁.2) z₂.2).1, by
      have h1 := QuotientGroup.eq.mp hab
      change (diagEmb z₁.1)⁻¹ * diagEmb z₂.1 ∈ K_𝔪 at h1
      rwa [← map_inv, ← map_mul] at h1⟩
  have hfin_S_n (x : GL (Fin 2) (New.𝔸f F)) :
      Finite (↥(T ⊓ (K_𝔫.map (MulAut.conj x).toMonoidHom).comap diagEmb) ⧸ Z_𝔪.subgroupOf _) := by
    have _ := finite_gl2_toroidal_stab 𝔫 hδ x
    let S := T ⊓ (K_𝔫.map (MulAut.conj x).toMonoidHom).comap diagEmb
    let toQ : (S ⧸ Z_𝔪.subgroupOf S) → (S ⧸ Z_𝔫.subgroupOf S) :=
      Quotient.map' id fun _ _ h ↦ by
        have h1 := QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.leftRel_apply.mpr (hZ_le h1)
    let f_inj : (S ⧸ Z_𝔪.subgroupOf S) → (S ⧸ Z_𝔫.subgroupOf S) × (Z_𝔫 ⧸ Z_𝔪.subgroupOf Z_𝔫) := fun g ↦
      let q := toQ g
      let hz : (q.out⁻¹ * g.out).1 ∈ Z_𝔫 :=
        (@QuotientGroup.eq S _ (Z_𝔫.subgroupOf S) q.out g.out).mp
          ((QuotientGroup.out_eq' q).trans (congrArg toQ (QuotientGroup.out_eq' g)).symm)
      (q, QuotientGroup.mk ⟨_, hz⟩)
    refine Finite.of_injective f_inj fun a b h ↦ ?_
    have hq := congrArg Prod.fst h; dsimp only [f_inj] at hq
    have hz := QuotientGroup.eq.mp (congrArg Prod.snd h)
    change (((toQ a).out⁻¹ * a.out).1)⁻¹ * ((toQ b).out⁻¹ * b.out).1 ∈ Z_𝔪 at hz
    rw [hq] at hz; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    change (a.out⁻¹ * b.out).1 ∈ Z_𝔪
    have heq : (a.out⁻¹ * b.out).1 = (((toQ b).out⁻¹ * a.out).1)⁻¹ * ((toQ b).out⁻¹ * b.out).1 := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rwa [heq]
  have hfin_S_sub {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (hK : K ≤ K_𝔫) (x : GL (Fin 2) (New.𝔸f F)) :
      Finite (↥(T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap diagEmb) ⧸ Z_𝔪.subgroupOf _) := by
    have _ := hfin_S_n x
    let inc : (↥(T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap diagEmb) ⧸ Z_𝔪.subgroupOf _) →
        (↥(T ⊓ (K_𝔫.map (MulAut.conj x).toMonoidHom).comap diagEmb) ⧸ Z_𝔪.subgroupOf _) :=
      Quotient.map'
        (Subgroup.inclusion (inf_le_inf_left T (Subgroup.comap_mono (Subgroup.map_mono hK))))
        fun _ _ h ↦ by
          have h1 := QuotientGroup.leftRel_apply.mp h
          exact QuotientGroup.leftRel_apply.mpr h1
    refine Finite.of_injective inc fun a b h ↦ ?_
    induction a using Quotient.inductionOn' with | h _ =>
    induction b using Quotient.inductionOn' with | h _ =>
    have h1 := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr h1
  let f_φ (x : GL (Fin 2) (New.𝔸f F)) : ℂ := φ (x⁻¹ * diagEmb δ * x)
  have hf_T : ∀ t ∈ T, ∀ x : GL (Fin 2) (New.𝔸f F), f_φ (diagEmb t * x) = f_φ x := fun t ht x ↦ by
    dsimp only [f_φ]; congr 1
    have htd : (diagEmb t)⁻¹ * diagEmb δ * diagEmb t = diagEmb δ := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, ← (ht : t * δ = δ * t)]; simp
    calc (diagEmb t * x)⁻¹ * diagEmb δ * (diagEmb t * x)
        = x⁻¹ * ((diagEmb t)⁻¹ * diagEmb δ * diagEmb t) * x := by group
      _ = x⁻¹ * diagEmb δ * x := by rw [htd]
  have hf_Kram : ∀ k ∈ K_ram, ∀ x, f_φ (x * k) = f_φ x := fun k hk x ↦ by
    dsimp only [f_φ]
    rw [show (x * k)⁻¹ * diagEmb δ * (x * k) = k⁻¹ * (x⁻¹ * diagEmb δ * x) * k by group,
      hφ.2.1 k hk, hφ.1 k⁻¹ (K_ram.inv_mem hk)]
  have hf_K'' : ∀ k ∈ K'', ∀ x, f_φ (x * k) = f_φ x := fun k hk x ↦ hf_Kram k hk.2 x
  -- Finite double-coset support via K₁(𝔫)-bi-invariant envelope `ind` of `φ`
  let ind (x : GL (Fin 2) (New.𝔸f F)) : ℂ :=
    if ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * x * v.out.1) ≠ 0 then 1 else 0
  have hind_test : IsGL2TestFn K_𝔫 ind := by
    have hL (k : GL (Fin 2) (New.𝔸f F)) (hk : k ∈ K_𝔫) (x : GL (Fin 2) (New.𝔸f F))
        (h : ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * (k * x) * v.out.1) ≠ 0) :
        ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * x * v.out.1) ≠ 0 := by
      rcases h with ⟨u, v, huv⟩
      let u' : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫 := QuotientGroup.mk (⟨k⁻¹, K_𝔫.inv_mem hk⟩ * u.out)
      obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (K_ram.subgroupOf K_𝔫) (⟨k⁻¹, K_𝔫.inv_mem hk⟩ * u.out)
      refine ⟨u', v, ?_⟩
      have heq : u'.out.1⁻¹ * x * v.out.1 = r.1.1⁻¹ * (u.out.1⁻¹ * (k * x) * v.out.1) := by
        have hr' : u'.out.1 = k⁻¹ * u.out.1 * r.1.1 := by simpa [Subgroup.coe_mul] using congrArg Subtype.val hr
        rw [hr']; group
      rwa [heq, hφ.1 r.1.1⁻¹ (K_ram.inv_mem r.2)]
    have hR (k : GL (Fin 2) (New.𝔸f F)) (hk : k ∈ K_𝔫) (x : GL (Fin 2) (New.𝔸f F))
        (h : ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * (x * k) * v.out.1) ≠ 0) :
        ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * x * v.out.1) ≠ 0 := by
      rcases h with ⟨u, v, huv⟩
      let v' : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫 := QuotientGroup.mk (⟨k, hk⟩ * v.out)
      obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (K_ram.subgroupOf K_𝔫) (⟨k, hk⟩ * v.out)
      refine ⟨u, v', ?_⟩
      have heq : u.out.1⁻¹ * x * v'.out.1 = (u.out.1⁻¹ * (x * k) * v.out.1) * r.1.1 := by
        have hr' : v'.out.1 = k * v.out.1 * r.1.1 := by simpa [Subgroup.coe_mul] using congrArg Subtype.val hr
        rw [hr']; group
      rwa [heq, hφ.2.1 r.1.1 r.2]
    refine ⟨fun k hk x ↦ by
        dsimp only [ind]; congr 1; exact propext ⟨hL k hk x, fun h ↦ hL k⁻¹ (K_𝔫.inv_mem hk) (k * x) (by simpa)⟩,
      fun k hk x ↦ by
        dsimp only [ind]; congr 1; exact propext ⟨hR k hk x, fun h ↦ hR k⁻¹ (K_𝔫.inv_mem hk) (x * k) (by simpa)⟩, ?_⟩
    · refine ((Set.toFinite (Set.univ : Set (K_𝔫 ⧸ K_ram.subgroupOf K_𝔫))).prod hφ.2.2 |>.image
        fun p : (K_𝔫 ⧸ K_ram.subgroupOf K_𝔫) × (GL (Fin 2) (New.𝔸f F) ⧸ K_ram) ↦
          (QuotientGroup.mk (p.1.out.1 * p.2.out) : GL (Fin 2) (New.𝔸f F) ⧸ K_𝔫)).subset fun q hq ↦ ?_
      have hex : ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * q.out * v.out.1) ≠ 0 := by
        change (if ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, φ (u.out.1⁻¹ * q.out * v.out.1) ≠ 0
          then (1 : ℂ) else 0) ≠ 0 at hq
        split_ifs at hq with h; exact h; exact absurd rfl hq
      obtain ⟨u, v, huv⟩ := hex
      let p : GL (Fin 2) (New.𝔸f F) ⧸ K_ram := QuotientGroup.mk (u.out.1⁻¹ * q.out * v.out.1)
      obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul K_ram (u.out.1⁻¹ * q.out * v.out.1)
      have hp : φ p.out ≠ 0 := by rwa [hr, hφ.2.1 r.1 r.2]
      refine ⟨(u, p), ⟨Set.mem_univ _, hp⟩, ?_⟩
      rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      have h1 : (u.out.1 * p.out)⁻¹ * q.out = r.1⁻¹ * v.out.1⁻¹ := by rw [hr]; group
      rw [h1]; exact K_𝔫.mul_mem (K_𝔫.inv_mem (hK_ram_le r.2)) (K_𝔫.inv_mem v.out.2)
  have hsupp_ind : Set.Finite {q : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T) |
      ind (q.out⁻¹ * diagEmb δ * q.out) ≠ 0} := by
    let c' : ConjClasses (GL (Fin 2) F ⧸ Z_𝔫) := ConjClasses.mk (QuotientGroup.mk δ)
    obtain ⟨sh, hsh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp c'.out_eq')
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective sh⁻¹
    obtain ⟨z, hz⟩ : ∃ z ∈ Z_𝔫, c'.out.out = z * (s * δ * s⁻¹) := by
      have hsh' : sh⁻¹ * QuotientGroup.mk δ * sh = c'.out := by
        rw [← hsh]; group
      have hmk : (QuotientGroup.mk (s * δ * s⁻¹) : GL (Fin 2) F ⧸ Z_𝔫) = QuotientGroup.mk c'.out.out := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs,
          inv_inv, QuotientGroup.out_eq', hsh']
      have hmem : (s * δ * s⁻¹)⁻¹ * c'.out.out ∈ Z_𝔫 := QuotientGroup.eq.mp hmk
      exact ⟨(s * δ * s⁻¹)⁻¹ * c'.out.out, hmem, by rw [hZ_cent _ hmem]; group⟩
    have hc'_ell : IsTotallyImaginaryElliptic c'.out.out := by
      obtain ⟨⟨a, rfl⟩, -⟩ := hz.1
      rw [hz.2]; exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hδ s⁻¹) a
    have hfin_c := finite_gl2_ell_support 𝔫 hind_test c' hc'_ell
    have htr_c : c'.out.out.1.trace ≠ 0 := by
      obtain ⟨⟨a, rfl⟩, -⟩ := hz.1
      rw [hz.2, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      have h1 : (Matrix.diagonal (fun _ : Fin 2 ↦ (a : F)) * (s * δ * s⁻¹).1).trace =
          (a : F) * δ.1.trace := by
        have htr_s : (s * δ * s⁻¹).1.trace = δ.1.trace := by
          rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp
        rw [← htr_s]; simp [Matrix.trace_fin_two, mul_add]
      rw [h1]; exact mul_ne_zero a.ne_zero htr
    have hproj_c : gl2ProjCentralizer 𝔫 c'.out.out = elemCentralizer c'.out.out :=
      gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔫 htr_c
    have hconj_map : ∀ t ∈ T, s * t * s⁻¹ ∈ gl2ProjCentralizer 𝔫 c'.out.out := fun t ht ↦ by
      rw [hproj_c]; change (s * t * s⁻¹) * c'.out.out = c'.out.out * (s * t * s⁻¹)
      rw [hz.2]
      calc (s * t * s⁻¹) * (z * (s * δ * s⁻¹))
          = ((s * t * s⁻¹) * z) * (s * δ * s⁻¹) := (mul_assoc _ _ _).symm
        _ = (z * (s * t * s⁻¹)) * (s * δ * s⁻¹) := by rw [← hZ_cent z hz.1 (s * t * s⁻¹)]
        _ = z * (s * (t * δ) * s⁻¹) := by group
        _ = z * (s * (δ * t) * s⁻¹) := by rw [(ht : t * δ = δ * t)]
        _ = z * (s * δ * s⁻¹) * (s * t * s⁻¹) := by group
    let Ψ : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T) →
        Quotient (gl2EllDoubleCosetSetoid 𝔫 c'.out.out) :=
      Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb s * g)) fun g₁ g₂ ⟨t, u, h⟩ ↦
        Quotient.sound ⟨⟨s * t.1 * s⁻¹, hconj_map t.1 t.2⟩, u, by
          rw [h, map_mul, map_mul, map_inv]; group⟩
    have hΨ_inj : Function.Injective Ψ := fun a b hab ↦ by
      induction a using Quotient.inductionOn' with | h g₁ =>
      induction b using Quotient.inductionOn' with | h g₂ =>
      obtain ⟨t, u, htu⟩ := Quotient.exact hab
      have ht' : t.1 * c'.out.out = c'.out.out * t.1 := hproj_c.le t.2
      have hs_t : s⁻¹ * t.1 * s ∈ T := by
        change (s⁻¹ * t.1 * s) * δ = δ * (s⁻¹ * t.1 * s)
        have h1 : t.1 * (s * δ * s⁻¹) = (s * δ * s⁻¹) * t.1 := by
          have h2 : t.1 * (z * (s * δ * s⁻¹)) = z * (s * δ * s⁻¹) * t.1 := by
            simpa only [← hz.2] using ht'
          rw [← mul_assoc t.1 z, ← hZ_cent z hz.1 t.1, mul_assoc z, mul_assoc z] at h2
          exact mul_left_cancel h2
        calc (s⁻¹ * t.1 * s) * δ = s⁻¹ * (t.1 * (s * δ * s⁻¹)) * s := by group
          _ = s⁻¹ * ((s * δ * s⁻¹) * t.1) * s := by rw [h1]
          _ = δ * (s⁻¹ * t.1 * s) := by group
      exact Quotient.sound ⟨⟨s⁻¹ * t.1 * s, hs_t⟩, u, by
        have h1 : diagEmb s * g₂ = diagEmb t.1 * (diagEmb s * g₁) * u.1 := htu
        rw [map_mul, map_mul, map_inv]
        calc g₂ = (diagEmb s)⁻¹ * (diagEmb s * g₂) := by group
          _ = (diagEmb s)⁻¹ * (diagEmb t.1 * (diagEmb s * g₁) * u.1) := by rw [h1]
          _ = (diagEmb s)⁻¹ * diagEmb t.1 * diagEmb s * g₁ * u.1 := by group⟩
    refine (hfin_c.preimage hΨ_inj.injOn).subset fun q hq ↦ ?_
    show ind ((Ψ q).out⁻¹ * diagEmb c'.out.out * (Ψ q).out) ≠ 0
    have hΨq : Ψ q = Quotient.mk _ (diagEmb s * q.out) := by nth_rw 1 [← Quotient.out_eq q]; rfl
    have hrel : (gl2EllDoubleCosetSetoid 𝔫 c'.out.out).r (diagEmb s * q.out) (Ψ q).out :=
      Quotient.exact (hΨq.symm.trans (Quotient.out_eq (Ψ q)).symm)
    obtain ⟨t, u, htu⟩ := hrel
    have ht' : t.1 * c'.out.out = c'.out.out * t.1 := hproj_c.le t.2
    have heq : (Ψ q).out⁻¹ * diagEmb c'.out.out * (Ψ q).out =
        u.1⁻¹ * (diagEmb z * (q.out⁻¹ * diagEmb δ * q.out)) * u.1 := by
      have htc : (diagEmb t.1)⁻¹ * diagEmb c'.out.out * diagEmb t.1 = diagEmb c'.out.out := by
        rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, ← ht']; simp
      have hstep : (diagEmb s)⁻¹ * diagEmb c'.out.out * diagEmb s = diagEmb z * diagEmb δ := by
        rw [hz.2, map_mul, map_mul, map_mul, map_inv,
          ← mul_assoc (diagEmb s)⁻¹ (diagEmb z), ← hZ_comm z hz.1 (diagEmb s)⁻¹]; group
      calc (Ψ q).out⁻¹ * diagEmb c'.out.out * (Ψ q).out
          = u.1⁻¹ * (q.out⁻¹ * ((diagEmb s)⁻¹ * ((diagEmb t.1)⁻¹ * diagEmb c'.out.out * diagEmb t.1) *
              diagEmb s) * q.out) * u.1 := by rw [htu]; group
        _ = u.1⁻¹ * (q.out⁻¹ * (diagEmb z * diagEmb δ) * q.out) * u.1 := by rw [htc, hstep]
        _ = u.1⁻¹ * (((q.out⁻¹ * diagEmb z) * diagEmb δ) * q.out) * u.1 := by simp only [mul_assoc]
        _ = u.1⁻¹ * (((diagEmb z * q.out⁻¹) * diagEmb δ) * q.out) * u.1 := by
              rw [← hZ_comm z hz.1 q.out⁻¹]
        _ = u.1⁻¹ * (diagEmb z * (q.out⁻¹ * diagEmb δ * q.out)) * u.1 := by group
    rw [heq, hind_test.2.1 u.1 u.2, hind_test.1 u.1⁻¹ (K_𝔫.inv_mem u.2), hind_test.1 _ hz.1.2]
    exact hq
  have hsupp_n : Set.Finite {q : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T) |
      ∃ k : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, f_φ (q.out * k.out.1) ≠ 0} :=
    hsupp_ind.subset fun q ⟨k, hk⟩ ↦ by
      show (if ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫,
        φ (u.out.1⁻¹ * (q.out⁻¹ * diagEmb δ * q.out) * v.out.1) ≠ 0 then (1 : ℂ) else 0) ≠ 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, k, by
        simpa [f_φ, mul_assoc] using hk⟩ h]
      exact one_ne_zero
  have hsupp_sub {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (hK : K ≤ K_𝔫)
      [Finite (K_𝔫 ⧸ K.subgroupOf K_𝔫)]
      (hsub_K : K'' ≤ K) :
      Set.Finite {q : Quotient (genDoubleCoset (diagEmb (F := F)) K T) |
        ∃ k : K ⧸ K''.subgroupOf K, f_φ (q.out * k.out.1) ≠ 0} := by
    let π : Quotient (genDoubleCoset (diagEmb (F := F)) K T) →
        Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T) :=
      Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨t, ⟨u.1, hK u.2⟩, h⟩
    have hfib (q₀ : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T)) :
        Set.Finite {q | π q = q₀} := by
      refine ((Set.toFinite (Set.univ : Set (K_𝔫 ⧸ K.subgroupOf K_𝔫))).image fun k ↦
        Quotient.mk (genDoubleCoset (diagEmb (F := F)) K T) (q₀.out * k.out.1)).subset fun q hq ↦ ?_
      obtain ⟨t, u, hu⟩ := Quotient.exact ((Quotient.out_eq q₀).trans
        (hq.symm.trans (congrArg π (Quotient.out_eq q).symm)))
      let k : K_𝔫 ⧸ K.subgroupOf K_𝔫 := QuotientGroup.mk u
      obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf K_𝔫) u
      refine ⟨k, Set.mem_univ _, ?_⟩
      rw [← Quotient.out_eq q]
      refine Quotient.sound ⟨t, ⟨r.1.1⁻¹, K.inv_mem (show r.1.1 ∈ K from r.2)⟩, ?_⟩
      change q.out = diagEmb t.1 * q₀.out * u.1 at hu
      have hr' : k.out.1 = u.1 * r.1.1 := congrArg Subtype.val hr
      rw [hu, hr']; group
    refine (hsupp_ind.biUnion fun q₀ _ ↦ hfib q₀).subset fun q ⟨k, hk⟩ ↦ ?_
    refine Set.mem_iUnion₂.mpr ⟨π q, ?_, rfl⟩
    obtain ⟨t, u, hu⟩ := Quotient.exact ((Quotient.out_eq (π q)).trans
      (congrArg π (Quotient.out_eq q).symm))
    let k_n : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫 := QuotientGroup.mk ⟨u.1 * k.out.1, K_𝔫.mul_mem u.2 (hK k.out.2)⟩
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (K_ram.subgroupOf K_𝔫)
      ⟨u.1 * k.out.1, K_𝔫.mul_mem u.2 (hK k.out.2)⟩
    show (if ∃ u v : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫,
      φ (u.out.1⁻¹ * ((π q).out⁻¹ * diagEmb δ * (π q).out) * v.out.1) ≠ 0 then (1 : ℂ) else 0) ≠ 0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k_n, k_n, by
      have hr' : k_n.out.1 = u.1 * k.out.1 * r.1.1 := congrArg Subtype.val hr
      have heq : k_n.out.1⁻¹ * ((π q).out⁻¹ * diagEmb δ * (π q).out) * k_n.out.1 =
          r.1.1⁻¹ * ((q.out * k.out.1)⁻¹ * diagEmb δ * (q.out * k.out.1)) * r.1.1 := by
        have htd : (diagEmb t.1)⁻¹ * diagEmb δ * diagEmb t.1 = diagEmb δ := by
          rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, ← (t.2 : t.1 * δ = δ * t.1)]; simp
        change q.out = diagEmb t.1 * (π q).out * u.1 at hu
        rw [hr', hu, show (diagEmb t.1 * (π q).out * u.1 * k.out.1)⁻¹ * diagEmb δ *
          (diagEmb t.1 * (π q).out * u.1 * k.out.1) =
          (u.1 * k.out.1)⁻¹ * ((π q).out⁻¹ * ((diagEmb t.1)⁻¹ * diagEmb δ * diagEmb t.1) *
            (π q).out) * (u.1 * k.out.1) by group, htd]
        group
      rwa [heq, hφ.2.1 r.1.1 r.2, hφ.1 r.1.1⁻¹ (K_ram.inv_mem r.2)]⟩ h]
    exact one_ne_zero
  have _ : Finite (K_𝔫 ⧸ K_𝔪.subgroupOf K_𝔫) :=
    finite_quotient_of_isOpen_isCompact F (isOpen_level1 F (quadRamModulus_ne_bot F d 𝔫))
      (isCompact_level1 F 𝔫.1)
  have h1 := orbitalSum_level_change (diagEmb (F := F)) (quadRamCore_le_K1 F d 𝔫) Z_𝔪 T
    hZ_𝔪_le_K'' (fun z hz ↦ hZ_cent z (hZ_le hz)) (fun z hz ↦ hZ_comm z (hZ_le hz))
    (hfin_S_sub (K1_quadRamModulus_le F d 𝔫)) f_φ hf_T hf_K''
    (hsupp_sub (K1_quadRamModulus_le F d 𝔫) (quadRamCore_le_K1 F d 𝔫))
  have h2 := orbitalSum_level_change (diagEmb (F := F)) (quadRamCore_le F d 𝔫) Z_𝔪 T
    hZ_𝔪_le_K'' (fun z hz ↦ hZ_cent z (hZ_le hz)) (fun z hz ↦ hZ_comm z (hZ_le hz))
    (hfin_S_sub hK_ram_le) f_φ hf_T hf_K'' (hsupp_sub hK_ram_le (quadRamCore_le F d 𝔫))
  have h3 := orbitalSum_level_change (diagEmb (F := F)) hK_ram_le Z_𝔪 T
    (hZ_𝔪_le_K''.trans (inf_le_inf_left T (Subgroup.comap_mono (quadRamCore_le F d 𝔫))))
    (fun z hz ↦ hZ_cent z (hZ_le hz)) (fun z hz ↦ hZ_comm z (hZ_le hz)) hfin_S_n f_φ hf_T hf_Kram hsupp_n
  have hproj_m : gl2ProjCentralizer 𝔪 δ = T :=
    gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔪 htr
  have hLHS_eq : ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ),
        (gl2EllStabCard 𝔪 δ q.out : ℂ)⁻¹ * quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) =
      ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔪 T),
        (genStabCard (diagEmb (F := F)) K_𝔪 Z_𝔪 T q.out : ℂ)⁻¹ *
          ∑' k : K_𝔪 ⧸ K''.subgroupOf K_𝔪, f_φ (q.out * k.out.1) := by
    have hset : gl2EllDoubleCosetSetoid 𝔪 δ = genDoubleCoset (diagEmb (F := F)) K_𝔪 T :=
      Setoid.ext fun g₁ g₂ ↦ by
        change (∃ t : gl2ProjCentralizer 𝔪 δ, ∃ k : K_𝔪, g₂ = diagEmb t.1 * g₁ * k.1) ↔
          (∃ t : T, ∃ k : K_𝔪, g₂ = diagEmb t.1 * g₁ * k.1)
        rw [hproj_m]
    have havg (x : GL (Fin 2) (New.𝔸f F)) :
        quadRamConjAvg F d 𝔫 φ x = ∑' k : K_𝔪 ⧸ K''.subgroupOf K_𝔪, φ (k.out.1⁻¹ * x * k.out.1) := by
      let _ : Fintype (QuadRamQuot F d 𝔫) := Fintype.ofFinite _
      rw [quadRamConjAvg_eq_sum, tsum_fintype]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsq : u.out.1 ^ 2 ∈ K'' := sq_mem_quadRamCore F d 𝔫 u.out.2
      rw [show u.out.1⁻¹ * x * u.out.1 = (u.out.1 ^ 2)⁻¹ * (u.out.1 * x * u.out.1⁻¹) * u.out.1 ^ 2 by rw [sq]; group,
        hφ.2.1 _ hsq.2, hφ.1 _ (K_ram.inv_mem hsq.2)]
    rw [← hset]; refine tsum_congr fun q ↦ ?_
    rw [show gl2EllStabCard 𝔪 δ q.out = genStabCard (diagEmb (F := F)) K_𝔪 Z_𝔪 T q.out by
      rw [gl2EllStabCard, genStabCard, hproj_m], havg]
    congr 1; exact tsum_congr fun k ↦ by dsimp only [f_φ]; congr 1; group
  have hRHS2 : ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) K_ram T),
        (genStabCard (diagEmb (F := F)) K_ram Z_𝔪 T q.out : ℂ)⁻¹ *
          ∑' k : K_ram ⧸ K''.subgroupOf K_ram, f_φ (q.out * k.out.1) =
      (K''.relIndex K_ram : ℂ) *
        ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) K_ram T),
          (genStabCard (diagEmb (F := F)) K_ram Z_𝔪 T q.out : ℂ)⁻¹ * f_φ q.out := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
    let _ : Fintype (K_ram ⧸ K''.subgroupOf K_ram) := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_congr rfl fun k _ ↦ hf_Kram k.out.1 k.out.2 q.out,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]; ring
  have hK''_ne : (K''.relIndex K_ram : ℂ) ≠ 0 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hKram_ne : (K_ram.relIndex K_𝔫 : ℂ) ≠ 0 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hRHS3 : ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T),
        (genStabCard (diagEmb (F := F)) K_𝔫 Z_𝔪 T q.out : ℂ)⁻¹ *
          ∑' k : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, f_φ (q.out * k.out.1) =
      (K_ram.relIndex K_𝔫 : ℂ) / (Z_𝔪.relIndex Z_𝔫 : ℂ) *
        ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) K_𝔫 T),
          (genStabCard (diagEmb (F := F)) K_𝔫 Z_𝔫 T q.out : ℂ)⁻¹ *
            quadRamK1Avg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
    have hst := genStabCard_center_relIndex (diagEmb (F := F)) K_𝔫 hZ_le T
      (fun z hz ↦ ⟨hZ_cent z hz δ, hz.2⟩) hZ_comm q.out
    have havg : ∑' k : K_𝔫 ⧸ K_ram.subgroupOf K_𝔫, f_φ (q.out * k.out.1) =
        (K_ram.relIndex K_𝔫 : ℂ) * quadRamK1Avg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) := by
      dsimp only [quadRamK1Avg, f_φ]; rw [← mul_assoc, mul_inv_cancel₀ hKram_ne, one_mul]
      exact tsum_congr fun k ↦ by congr 1; group
    rw [hst, Nat.cast_mul, mul_inv, havg]; ring
  rw [hLHS_eq, ← h1, h2, hRHS2, ← mul_assoc, inv_mul_cancel₀ hK''_ne, one_mul, h3, hRHS3]

end Lib.HilbertGalois
