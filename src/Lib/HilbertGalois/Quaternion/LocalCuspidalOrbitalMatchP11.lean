module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP09
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP10
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_eq_cusp_sub_k2 {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) (ψ : Multiplicative (New.ResField v₀) →* ℂˣ)
    {a0 : New.ResField v₀} (ha0 : ψ (Multiplicative.ofAdd a0) ≠ 1)
    (M : GL (Fin 2) (New.ResField v₀)) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (cuspSubgroup (New.ResField v₀)) (cuspChar θ ψ)).character M -
      (indRep (k2Subgroup v₀ K₂ hdeg) (θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom)).character M =
      depth0CuspidalChar v₀ K₂ θ M := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have hq2 : 2 ≤ v₀.q := v₀.one_lt_q
  by_cases hsc : ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
  · obtain ⟨c, rfl⟩ := hsc
    rw [cuspRep_character_scalar, k2Rep_character_scalar, depth0CuspidalChar_scalar]
    ring
  · by_cases hparab : ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
    · obtain ⟨c, hc⟩ := hparab
      have hr : ∃ r : k, M.val.charpoly.IsRoot r := by
        refine ⟨c.1, ?_⟩
        obtain ⟨htrN, hdetN⟩ := mat2_nilpotent_trace_det _ hc
        have htr' : M.val.trace = c.1 + c.1 := by
          have h0 : (M.val - Matrix.scalar (Fin 2) c.1).trace = M.val.trace - (c.1 + c.1) := by
            simp [Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
          rw [h0] at htrN; exact sub_eq_zero.mp htrN
        have hdet' : M.val.det = c.1 * c.1 := by
          have h0 : (M.val - Matrix.scalar (Fin 2) c.1).det =
              M.val.det - c.1 * M.val.trace + c.1 * c.1 := by
            simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
          rw [h0, htr'] at hdetN; linear_combination hdetN
        rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_C, htr', hdet']
        ring
      rw [cuspRep_character_parabolic θ ψ ha0 hsc c hc,
        k2Rep_character_zero_of_split hdeg θ hsc hr, sub_zero,
        depth0CuspidalChar_parabolic v₀ K₂ θ hsc hc]
    · by_cases hsplit : ∃ a b : kˣ, a ≠ b ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧
          (M.det : k) = a.1 * b.1
      · obtain ⟨a, b, hab, htr, hdet⟩ := hsplit
        have hno_dbl : ∀ c : kˣ, (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 ≠ 0 := by
          intro c hc
          obtain ⟨htrN, hdetN⟩ := mat2_nilpotent_trace_det _ hc
          have htr' : M.val.trace = c.1 + c.1 := by
            have h0 : (M.val - Matrix.scalar (Fin 2) c.1).trace = M.val.trace - (c.1 + c.1) := by
              simp [Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
            rw [h0] at htrN; exact sub_eq_zero.mp htrN
          have hdet' : M.val.det = c.1 * c.1 := by
            have h0 : (M.val - Matrix.scalar (Fin 2) c.1).det =
                M.val.det - c.1 * M.val.trace + c.1 * c.1 := by
              simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
            rw [h0, htr'] at hdetN; linear_combination hdetN
          have htr_ab : c.1 + c.1 = a.1 + b.1 := htr'.symm.trans htr
          have hdet_ab : c.1 * c.1 = a.1 * b.1 := by
            simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet'.symm.trans hdet
          have h0 : (c.1 - a.1) * (c.1 - b.1) = 0 := by
            calc (c.1 - a.1) * (c.1 - b.1)
                = c.1 * c.1 - c.1 * (a.1 + b.1) + a.1 * b.1 := by ring
              _ = c.1 * c.1 - c.1 * (c.1 + c.1) + c.1 * c.1 := by rw [← htr_ab, ← hdet_ab]
              _ = 0 := by ring
          rcases mul_eq_zero.mp h0 with ha_eq | hb_eq
          · exact hab (Units.ext (by
              have hca : c.1 = a.1 := sub_eq_zero.mp ha_eq
              rw [hca] at htr_ab
              exact add_left_cancel htr_ab))
          · exact hab (Units.ext (by
              have hcb : c.1 = b.1 := sub_eq_zero.mp hb_eq
              rw [hcb] at htr_ab
              exact (add_right_cancel htr_ab).symm))
        have hr : ∃ r : k, M.val.charpoly.IsRoot r := by
          refine ⟨a.1, ?_⟩
          rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_C, ← Matrix.GeneralLinearGroup.val_det_apply, htr, hdet]
          ring
        rw [cuspRep_character_zero_of_no_double_root θ ψ hno_dbl,
          k2Rep_character_zero_of_split hdeg θ hsc hr, sub_zero,
          depth0CuspidalChar_splitReg v₀ K₂ θ hab htr hdet]
      · obtain ⟨x, hx_ne, hcp⟩ := mat2_elliptic_exists_roots v₀ K₂ hdeg M hparab hsplit
        have hno_root : ∀ r : k, ¬ M.val.charpoly.IsRoot r := by
          intro r hr
          have hr' : ((M : Matrix (Fin 2) (Fin 2) k).charpoly.map (algebraMap k K₂)).IsRoot
              (algebraMap k K₂ r) := by
            simpa [Polynomial.IsRoot, Polynomial.eval_map] using congrArg (algebraMap k K₂) hr
          rw [hcp] at hr'
          simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr'
          have hinj : ∀ z : K₂, z = algebraMap k K₂ r → z ^ v₀.q = z := by
            rintro z rfl; rw [← map_pow, res_pow_q]
          rcases hr' with hx | hxq
          · exact hx_ne (hinj x.1 hx.symm)
          · have hpow : (x.1 ^ v₀.q) ^ v₀.q = x.1 ^ v₀.q := hinj _ hxq.symm
            rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdeg] at hpow
            exact hx_ne hpow.symm
        have hno_dbl : ∀ c : kˣ, (M.val - Matrix.scalar (Fin 2) c.1) ^ 2 ≠ 0 := by
          intro c hc
          apply hparab
          exact ⟨c, hc⟩
        rw [cuspRep_character_zero_of_no_double_root θ ψ hno_dbl,
          k2Rep_character_elliptic hdeg θ hno_root x hcp, zero_sub,
          depth0CuspidalChar_elliptic v₀ K₂ hdeg θ hx_ne hcp]

structure IrredData (G : Type) [Group G] where
  carrier : Type
  ab : AddCommGroup carrier
  mod : Module ℂ carrier
  fd : FiniteDimensional ℂ carrier
  rep : Representation ℂ G carrier
  irred : rep.IsIrreducible

attribute [instance] IrredData.ab IrredData.mod IrredData.fd IrredData.irred

lemma subrepresentation_isCompl_character {G : Type} [Group G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (S T : Subrepresentation ρ)
    (hcompl : IsCompl S.toSubmodule T.toSubmodule) (g : G) :
    ρ.character g = S.toRepresentation.character g + T.toRepresentation.character g := by
  let e : (S.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule hcompl
  have he_map : ρ g ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g) := by
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change (ρ g) ((e (x, y) : V)) = (e ((S.toRepresentation g x, T.toRepresentation g y)) : V)
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add]
    rfl
  have htr : LinearMap.trace ℂ V (ρ g) =
      LinearMap.trace ℂ (S.toSubmodule × T.toSubmodule)
        (LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g)) := by
    have hconj2 : e.toLinearMap ∘ₗ
        LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g) ∘ₗ
        e.symm.toLinearMap = ρ g := by
      rw [← LinearMap.comp_assoc, ← he_map, LinearMap.comp_assoc,
        show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext v; simp,
        LinearMap.comp_id]
    rw [← hconj2]
    exact LinearMap.trace_conj' (LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g)) e
  rw [Representation.character, Representation.character, Representation.character, htr,
    LinearMap.trace_prodMap']

lemma rep_decomp {G : Type} [Group G] [Finite G] (n : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ L : List (IrredData G), ∀ g : G, ρ.character g = (L.map fun d => d.rep.character g).sum := by
  intro V _ _ _ ρ hn
  by_cases hn0 : n = 0
  · refine ⟨[], fun g => ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp (hn.trans hn0)
    simp [Representation.character, Subsingleton.elim (ρ g) 0]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ hpos)
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h0 => by
      obtain ⟨x, hx0⟩ := exists_ne (0 : V)
      have hx : x ∈ (⊤ : Subrepresentation ρ) := trivial
      rw [← h0] at hx
      exact hx0 hx⟩⟩
    let P_set : Set ℕ := {m | ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ Module.finrank ℂ S.toSubmodule = m}
    have hP_ne : P_set.Nonempty :=
      ⟨Module.finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule, ⊤, bot_ne_top.symm, rfl⟩
    let m₀ := Nat.find hP_ne
    obtain ⟨S, hS_ne_bot, hS_rank⟩ := Nat.find_spec hP_ne
    have hS_nt : Nontrivial S.toSubmodule := by
      have hS_mod_ne : S.toSubmodule ≠ ⊥ := fun h0 => hS_ne_bot (Subrepresentation.toSubmodule_injective h0)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_mod_ne
      exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hS_irred : S.toRepresentation.IsIrreducible := by
      rw [Representation.IsIrreducible]
      refine
        { exists_pair_ne := ⟨⊥, ⊤, fun h0 => by
            obtain ⟨x, hx0⟩ := exists_ne (0 : S.toSubmodule)
            have hx_mem : x ∈ (⊤ : Subrepresentation S.toRepresentation) := trivial
            rw [← h0] at hx_mem
            exact hx0 hx_mem⟩
          eq_bot_or_eq_top := fun U => by
            let U' : Subrepresentation ρ :=
              { toSubmodule := U.toSubmodule.map S.toSubmodule.subtype
                apply_mem_toSubmodule := fun g _ hw => by
                  obtain ⟨⟨x, hxS⟩, hxU, rfl⟩ := hw
                  exact ⟨S.toRepresentation g ⟨x, hxS⟩, U.apply_mem_toSubmodule g hxU, rfl⟩ }
            by_cases hU' : U' = ⊥
            · left
              apply Subrepresentation.toSubmodule_injective
              ext ⟨x, hxS⟩
              have hx_iff : x ∈ U'.toSubmodule ↔ (⟨x, hxS⟩ : S.toSubmodule) ∈ U.toSubmodule := by
                constructor
                · rintro ⟨⟨y, hyS⟩, hyU, hyx⟩
                  have hxy : (⟨x, hxS⟩ : S.toSubmodule) = ⟨y, hyS⟩ := Subtype.ext hyx.symm
                  rw [hxy]; exact hyU
                · intro hxU; exact ⟨⟨x, hxS⟩, hxU, rfl⟩
              change (⟨x, hxS⟩ : S.toSubmodule) ∈ U.toSubmodule ↔
                (⟨x, hxS⟩ : S.toSubmodule) ∈ (⊥ : Submodule ℂ S.toSubmodule)
              rw [← hx_iff, hU']
              change x ∈ (⊥ : Submodule ℂ V) ↔ (⟨x, hxS⟩ : S.toSubmodule) = 0
              rw [Submodule.mem_bot, Subtype.ext_iff]
              rfl
            · right
              have hle_sub : U'.toSubmodule ≤ S.toSubmodule := by
                rintro _ ⟨⟨x, hxS⟩, _, rfl⟩; exact hxS
              have hm_le : m₀ ≤ Module.finrank ℂ U'.toSubmodule :=
                Nat.find_min' hP_ne ⟨U', hU', rfl⟩
              have heq_sub : U'.toSubmodule = S.toSubmodule :=
                Submodule.eq_of_le_of_finrank_le hle_sub (hS_rank.symm ▸ hm_le)
              apply Subrepresentation.toSubmodule_injective
              ext ⟨x, hxS⟩
              change (⟨x, hxS⟩ : S.toSubmodule) ∈ U.toSubmodule ↔ True
              simp only [iff_true]
              have hx' : x ∈ U'.toSubmodule := heq_sub ▸ hxS
              obtain ⟨⟨y, hyS⟩, hyU, hyx⟩ := hx'
              have hxy : (⟨x, hxS⟩ : S.toSubmodule) = ⟨y, hyS⟩ := Subtype.ext hyx.symm
              rw [hxy]; exact hyU }
    have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨T_mod, hcompl_mod⟩ := MonoidAlgebra.Submodule.exists_isCompl S.asSubmodule
    let T : Subrepresentation ρ := Subrepresentation.ofSubmodule' T_mod
    have hcompl_rep : IsCompl S T :=
      (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm.isCompl_iff.mp hcompl_mod
    have hcompl : IsCompl S.toSubmodule T.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl_rep.inf_eq_bot),
       codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl_rep.sup_eq_top)⟩
    have hsum_dim : Module.finrank ℂ S.toSubmodule + Module.finrank ℂ T.toSubmodule = n := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule T.toSubmodule
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn] at h1
      exact h1.symm
    have hS_pos : 0 < Module.finrank ℂ S.toSubmodule := Module.finrank_pos
    have hm_lt : Module.finrank ℂ T.toSubmodule < n := by omega
    obtain ⟨L', hL'⟩ := rep_decomp (Module.finrank ℂ T.toSubmodule) T.toRepresentation rfl
    refine ⟨⟨S.toSubmodule, inferInstance, inferInstance, inferInstance, S.toRepresentation, hS_irred⟩ :: L',
      fun g => ?_⟩
    rw [subrepresentation_isCompl_character ρ S T hcompl g, hL' g]
    rfl
termination_by n

noncomputable def dedupIso {G : Type} [Group G] : List (IrredData G) → List (IrredData G)
  | [] => []
  | x :: xs =>
    let r := dedupIso xs
    if ∃ y ∈ r, Nonempty (x.rep.Equiv y.rep) then r else x :: r

lemma dedupIso_mem_equiv {G : Type} [Group G] :
    ∀ (L : List (IrredData G)) {x : IrredData G}, x ∈ L →
      ∃ y ∈ dedupIso L, Nonempty (x.rep.Equiv y.rep)
  | [], _, hx => absurd hx (by simp)
  | x :: xs, z, hz => by
    dsimp only [dedupIso]
    rcases List.mem_cons.mp hz with rfl | hzs
    · split_ifs with hex
      · exact hex
      · exact ⟨z, List.mem_cons_self, ⟨Representation.Equiv.refl _⟩⟩
    · obtain ⟨y, hyr, hy⟩ := dedupIso_mem_equiv xs hzs
      split_ifs with hex
      · exact ⟨y, hyr, hy⟩
      · exact ⟨y, List.mem_cons_of_mem _ hyr, hy⟩

lemma dedupIso_pairwise {G : Type} [Group G] :
    ∀ (L : List (IrredData G)), (dedupIso L).Pairwise (fun a b => IsEmpty (a.rep.Equiv b.rep))
  | [] => List.Pairwise.nil
  | x :: xs => by
    dsimp only [dedupIso]
    split_ifs with hex
    · exact dedupIso_pairwise xs
    · refine List.Pairwise.cons ?_ (dedupIso_pairwise xs)
      intro y hy
      constructor
      intro e
      exact hex ⟨y, hy, ⟨e⟩⟩

lemma dedupIso_pairwise_not_equiv {G : Type} [Group G] (L : List (IrredData G))
    (i j : Fin (dedupIso L).length) (hij : i ≠ j) :
    IsEmpty ((dedupIso L)[i].rep.Equiv (dedupIso L)[j].rep) := by
  have hpw := List.pairwise_iff_getElem.mp (dedupIso_pairwise L)
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hpw i.1 j.1 i.2 j.2 hlt
  · exact absurd (Fin.ext heq) hij
  · constructor
    intro e
    exact (hpw j.1 i.1 j.2 i.2 hgt).false e.symm

end Lib.HilbertGalois.LCO
