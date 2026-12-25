CXX = clang++
FLAGS = -std=c++17 -O3 -fno-fast-math -ffp-contract=off

.PHONY: all test
all: build/check
	./build/check rows.txt 75
	python3 matrices.py rows.txt

test: build/check
	./build/check rows.txt 24

build/check: check.cpp
	mkdir -p build
	$(CXX) $(FLAGS) check.cpp -o build/check
