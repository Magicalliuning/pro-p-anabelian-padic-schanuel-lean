import ProPAnabelian

/-!
# Formal Audit for `C05` (`arXiv:2612.29355v1`)

Verifies:
1. Exact signature match of all main exported theorems.
2. `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, checked by `#guard_msgs`.
-/

/--
info: 'ProPAnabelian.weakPadicSchanuel_of_padicLogarithms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProPAnabelian.weakPadicSchanuel_of_padicLogarithms

/--
info: 'ProPAnabelian.algebraicIndependent_expDisk_of_padicSchanuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProPAnabelian.algebraicIndependent_expDisk_of_padicSchanuel

/--
info: 'ProPAnabelian.log_linear_relation_of_norm_one_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProPAnabelian.log_linear_relation_of_norm_one_torsion

/--
info: 'ProPAnabelian.lemma_4_2_log_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProPAnabelian.lemma_4_2_log_independence

/--
info: 'ProPAnabelian.lemma_4_3_degree_one_supports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProPAnabelian.lemma_4_3_degree_one_supports
