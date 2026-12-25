# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -j1 -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(shell find AngleSum -name '*.lean' | sort)

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@.tmp $< && mv $@.tmp $@
	@echo "built $*"

# Every import of a file of this project is a dependency.
$(shell mkdir -p .lake && grep -H '^import AngleSum' $(SOURCES) | \
	sed -E 's|^(.*)\.lean:import (.*)$$|\1 \2|' | \
	awk '{gsub(/\./,"/",$$2); print "$(OUT)/" $$1 ".olean: $(OUT)/" $$2 ".olean"}' > .lake/deps.mk)
include .lake/deps.mk
.PHONY: all
