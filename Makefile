LAKE ?= lake
PYTHON ?= python3

.PHONY: all paper check check-lean check-examples clean

all: paper

# The paper sources and their build are in overleaf/, a separate repository.
paper:
	$(MAKE) -C overleaf paper

check: check-lean

# lakefile.toml makes warnings fatal. Both entrypoints check their transitive
# axioms when built; no generated inventories or external scripts are required.
check-lean:
	$(LAKE) build Paper Report

# Each script checks exact identities or finite instances. Assert statements
# are part of the checks, so reject an interpreter running in optimized mode.
check-examples:
	@$(PYTHON) -c 'import sys; sys.exit(0 if __debug__ else "Checks need Python assertions enabled")'
	@set -e; for script in checks/algebra/guarded_basis.py checks/algebra/guarded_width.py \
		checks/algebra/two_players.py checks/rounds/observations.py checks/rounds/missing_point.py \
		checks/rounds/finite_laws.py checks/rounds/offers.py checks/rounds/boundary.py \
		checks/rounds/scales.py checks/rounds/algebraic.py checks/rounds/curves.py \
		checks/rounds/hexagons.py checks/rounds/four_digits.py \
		checks/rounds/lottery_size.py checks/rounds/comparison.py \
		checks/rounds/predicates.py checks/rounds/realization.py \
		checks/rounds/noise.py checks/rounds/private_state.py; do \
			echo "$$script"; $(PYTHON) "$$script"; \
		done

clean:
	$(MAKE) -C overleaf clean

.PHONY: papers
papers:
	$(MAKE) -C overleaf papers
